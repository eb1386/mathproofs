"""Check the complete-four-set branch of the eight-point antipodal inequality.

All arrays contain integers. A local family of quartets occupies a 2-by-6
table. Bounding the possible active triples separately in its two directions
leaves 2,691 cases, tested directly with the independent compatibility rules.
Pass --residual FILE to write these cases for a separate verifier.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path

import numpy as np


def subsets(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]


PAIRS = subsets(4, 2)
TRIPLES = subsets(8, 3)
ALL = 255
HALF = 15
PAIR_REVERSED = np.array(
    [sum((1 << (5-i)) for i in range(6) if word >> i & 1) for word in range(64)],
    dtype=np.int16,
)


def local_geometry():
    # Bits 0..5 and 6..11 specify feasible Y-pair quartets on opposite X-pairs.
    states = np.arange(4096, dtype=np.int16)
    left, right = states % 64, states // 64
    directional = []
    for side, opposite in ((left, right), (right, left)):
        balanced = side & PAIR_REVERSED[opposite]
        point_data = []
        for point in range(4):
            bit = 1 << point
            triangle = np.ones(len(states), dtype=np.int16)
            extensions = np.zeros(len(states), dtype=np.int16)
            for i, pair in enumerate(PAIRS):
                if pair & bit:
                    extensions |= ((balanced >> i) & 1) * (pair ^ bit)
                else:
                    triangle &= (opposite >> i) & 1
            point_data.append((bit, triangle, extensions))
        directional.append(point_data)
    return left & PAIR_REVERSED[right], directional


LOCAL_D, LOCAL = local_geometry()


def maxima_by_split_mask(values):
    best = np.zeros(64, dtype=np.int16)
    np.maximum.at(best, LOCAL_D, values)
    return best


@cache
def two_x_bound(active_y, first_has_x_extension, second_has_x_extension):
    values = np.zeros(4096, dtype=np.int16)
    for points, has_x in zip(LOCAL, (first_has_x_extension, second_has_x_extension)):
        for bit, triangle, extensions_y in points:
            passes = bool(has_x & bit) | ((extensions_y & active_y) == active_y)
            values += triangle * (extensions_y != 0) * passes
    return maxima_by_split_mask(values)


@cache
def two_y_bound(first_needs_x, second_needs_x, first_allowed, second_allowed):
    values = np.zeros(4096, dtype=np.int16)
    for points, required, allowed in zip(
        LOCAL, (first_needs_x, second_needs_x), (first_allowed, second_allowed)
    ):
        for bit, triangle, extensions_x in points:
            if allowed & bit:
                values += triangle * ((extensions_x != 0) | (not required))
    return maxima_by_split_mask(values)


def encode_rows_and_columns():
    # D has 18 bits for the successful 2+2 splits. Taking the opposite X
    # pair also takes the opposite Y pair, reversing six-bit order.
    masks = np.arange(1 << 18, dtype=np.int32)
    rows = [((masks >> (6*i)) & 63).astype(np.uint8) for i in range(3)]
    columns = []
    for j in range(3):
        col = np.zeros(len(masks), dtype=np.uint8)
        for i in range(3):
            col |= ((rows[i] >> j) & 1) << i
            col |= ((rows[i] >> (5-j)) & 1) << (5-i)
        columns.append(col)
    popcount = np.array([n.bit_count() for n in range(64)], dtype=np.int16)
    return rows, columns, sum(popcount[r] for r in rows)


def matrix_representatives():
    def relabel(row, perm):
        return sum(1 << i for i in range(4) if row >> perm[i] & 1)

    for increasing in combinations(range(1, 19), 4):
        rows = tuple(v - i for i, v in enumerate(increasing))
        canonical = min(
            tuple(sorted(relabel(r, perm) for r in rows))
            for perm in permutations(range(4))
        )
        if rows == canonical:
            yield rows


def residual_cases():
    rows, columns, d = encode_rows_and_columns()
    counts = Counter()
    cases = []
    max_when_y_empty = 0
    for u in matrix_representatives():
        size = sum(r.bit_count() for r in u)
        full_columns = [1 << i for i in range(4) if all(r >> i & 1 for r in u)]
        # Full columns of U can be permuted arbitrarily without changing U.
        for b in range(len(full_columns) + 1):
            active_y = sum(full_columns[:b])
            central = int(bool(active_y))
            gap = 5*(4+b) - 8*(central+size+d)
            for i, pair in enumerate(PAIRS[:3]):
                a, b_side = [u[j] for j in range(4) if pair >> j & 1]
                c, d_side = [u[j] for j in range(4) if not pair >> j & 1]
                table = two_x_bound(active_y, c | d_side, a | b_side)
                gap = gap + 5*table[rows[i]]
            for j, pair in enumerate(PAIRS[:3]):
                opposite = HALF ^ pair
                first = sum(1 << i for i in range(4) if (u[i] & opposite) == opposite)
                second = sum(1 << i for i in range(4) if (u[i] & pair) == pair)
                table = two_y_bound(bool(active_y & pair), bool(active_y & opposite), first, second)
                gap = gap + 5*table[columns[j]]
            if not active_y:
                max_when_y_empty = max(max_when_y_empty, int(gap.max()))
            bad = np.flatnonzero(gap > 0)
            counts[b] += 1
            cases.extend((*u, active_y, int(mask)) for mask in bad)
    # If the central split instead succeeds with b=0, its cost lowers the
    # score by 8 and leaves all bounds on active triples unchanged.
    if max_when_y_empty != 6:
        raise ArithmeticError(("unexpected maximum with no active Y triples", max_when_y_empty))
    if [counts[i] for i in range(5)] != [230, 87, 22, 5, 1]:
        raise ArithmeticError(("unexpected orbit counts", counts))
    if len(cases) != 2691:
        raise ArithmeticError(("unexpected residual count", len(cases)))
    return cases


def representative(side):
    return min(side, ALL ^ side)


def selected_splits(u, active_y, mask):
    selected = {HALF} if active_y else set()
    for i in range(4):
        for j in range(4):
            if u[i] >> j & 1:
                selected.add(representative((HALF ^ (1 << i)) | (1 << (4 + j))))
    for i, first in enumerate(PAIRS[:3]):
        for j, second in enumerate(PAIRS):
            if mask >> (6*i+j) & 1:
                selected.add(representative(first | (second << 4)))
    return selected


def contains_clique(neighbors, target):
    @cache
    def visit(mask, needed):
        if needed <= 0:
            return True
        if mask.bit_count() < needed:
            return False
        # Proper greedy coloring bounds every clique by the colors it uses.
        pending, order, colors, color = mask, [], [], 0
        while pending:
            color += 1
            available = pending
            while available:
                bit = available & -available
                j = bit.bit_length() - 1
                order.append(j)
                colors.append(color)
                available &= ~(bit | neighbors[j])
                pending ^= bit
        for j, upper in zip(reversed(order), reversed(colors)):
            if upper < needed:
                return False
            if visit(mask & neighbors[j], needed - 1):
                return True
            mask ^= 1 << j
        return False

    return visit((1 << len(neighbors)) - 1, target)


def possible_violation(case):
    u, active_y, mask = case[:4], case[4], case[5]
    splits = selected_splits(u, active_y, mask)
    forced = [s for s in TRIPLES if s & HALF == s or
              (not s & HALF and active_y & (HALF ^ (s >> 4)))]
    fourth = {s: sum(1 << i for i in range(8) if not (s >> i & 1)
                     and representative(s | (1 << i)) in splits) for s in TRIPLES}

    def compatible(s, t):
        if not fourth[s] & ~t or not fourth[t] & ~s:
            return False
        return bool(s & t) or not (ALL ^ (s | t)) & ~fourth[s]

    if not all(compatible(s, t) for s in forced for t in forced):
        return False
    optional = [s for s in TRIPLES if s not in forced and s & HALF
                and all(compatible(s, t) for t in forced)]
    neighbors = [sum(1 << j for j, t in enumerate(optional) if s != t and compatible(s, t))
                 for s in optional]
    return contains_clique(neighbors, 8*len(splits)//5 + 1 - len(forced))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--residual", type=Path)
    args = parser.parse_args()
    cases = residual_cases()
    if args.residual:
        with args.residual.open("w", encoding="ascii", newline="\n") as stream:
            for row in cases:
                stream.write("\t".join(map(str, row)) + "\n")
    for case in cases:
        if possible_violation(case):
            raise ArithmeticError(("possible violation", case))
    print(f"n = 8, 4 b4 >= 5 b3, {345 * (1 << 18)} configurations, {len(cases)} residual cases, 0 violations")


if __name__ == "__main__":
    main()
