"""Verify the distribution table by exact polynomial identities in Z[x,t]."""

from dataclasses import dataclass
from itertools import combinations, permutations, product
from collections import Counter

class Polynomial(dict):
    """A sparse exact polynomial in x,t with integer coefficients."""

    def __init__(self, terms=0):
        if isinstance(terms, int):
            terms = {(0, 0): terms}
        super().__init__((key, value) for key, value in terms.items() if value)

    def __add__(self, other):
        terms = dict(self)
        for key, value in Polynomial(other).items():
            terms[key] = terms.get(key, 0) + value
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -value for key, value in self.items()})

    def __sub__(self, other):
        return self + (-Polynomial(other))

    def __rsub__(self, other):
        return Polynomial(other) + (-self)

    def __mul__(self, other):
        terms = {}
        for (i, j), value in self.items():
            for (k, l), coefficient in Polynomial(other).items():
                key = (i+k, j+l)
                terms[key] = terms.get(key, 0) + value*coefficient
        return Polynomial(terms)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = Polynomial(1)
        for _ in range(exponent):
            result = result * self
        return result


x = Polynomial({(1, 0): 1})
t = Polynomial({(0, 1): 1})
UP, DOWN = 1, 2
# Triple bits correspond in order to 123, 132, 213, 231, 312, 321.
P123, P132, P213, P231, P312, P321 = (1 << i for i in range(6))


@dataclass(frozen=True, order=True)
class Profile:
    root: int  # +1 direct sum, -1 skew sum, 0 singleton
    pairs: int
    triples: int
    first_max: bool
    last_min: bool


SINGLETON = Profile(0, 0, 0, True, True)


def combine(a, b, sign):
    if a.root == sign:
        return None  # the shortest initial summand must be indecomposable
    triples = a.triples | b.triples
    if sign == 1:
        if (a.pairs | b.pairs) & UP:
            triples |= P123
        if a.pairs & DOWN:
            triples |= P213
        if b.pairs & DOWN:
            triples |= P132
        p = Profile(sign, a.pairs | b.pairs | UP, triples, False, False)
        delta = 0
    else:
        if (a.pairs | b.pairs) & DOWN:
            triples |= P321
        if a.pairs & UP:
            triples |= P231
        if b.pairs & UP:
            triples |= P312
        p = Profile(sign, a.pairs | b.pairs | DOWN, triples, a.first_max, b.last_min)
        delta = int(not (a.last_min and b.first_max))
    return (p, delta) if triples.bit_count() <= 3 else None


def grammar():
    states = {SINGLETON}
    while True:
        edges = []
        found = set(states)
        for a, b, sign in product(sorted(states), sorted(states), (1, -1)):
            value = combine(a, b, sign)
            if value is not None:
                p, delta = value
                found.add(p)
                edges.append((p, a, b, delta))
        if found == states:
            return sorted(states), edges
        states = found


def numerators(states, edges, denominator):
    # Derive candidates from short rows. Their subsequent polynomial identity
    # checks certify them independently of this truncation and the chosen D.
    limit = 13
    rows = [{p: Polynomial() for p in states} for _ in range(limit + 1)]
    rows[1][SINGLETON] = Polynomial(1)
    for n in range(2, limit + 1):
        for p, a, b, delta in edges:
            rows[n][p] += t**delta * sum(
                rows[i][a] * rows[n-i][b] for i in range(1, n)
            )
    result = {}
    for p in states:
        truncated = denominator * sum(x**n * rows[n][p] for n in range(1, limit+1))
        result[p] = Polynomial({w: c for w, c in truncated.items() if w[0] <= limit})
    return result


def distribution_table():
    common = 1+x+2*x**2
    linear_denom = (1-x)**2

    def linear(a, slope):
        # Row at n=3 is a, then add slope per step in n.
        return common*linear_denom + x**3*(a*(1-x)+slope*x), linear_denom

    def finite(at3, at4=0):
        return common + x**3*at3 + x**4*at4, Polynomial(1)

    return [
        ([7], (1+(1-t)*x**2-(1-t)**2*x**3, 1-x-t*x**2+t*(1-t)*x**3)),
        ([11, 13, 14, 19, 21, 22, 42, 44, 50, 52], linear(2+t, t)),
        ([15, 23, 46, 54], linear(1+t, 0)),
        ([25, 26, 28], linear(3, 1)),
        ([27, 29, 30, 58, 60], linear(2, 0)),
        ([31, 62], linear(1, 0)),
        ([35, 37], finite(1+2*t, t)),
        ([38], linear(1+2*t, t)),
        ([39], finite(2*t, t)),
        ([41, 49], finite(2+t, 1)),
        ([43, 45, 51, 53], finite(1+t)),
        ([47, 55], finite(t)),
        ([56], (Polynomial(1), 1-x-x**2)),
        ([57], finite(2, 1)),
        ([59, 61], finite(1)),
        ([63], finite(0)),
    ]


def certify():
    states, edges = grammar()
    d = (1-x)**2 * (1-x-x**2) * (1-x-t*x**2+t*(1-t)*x**3)
    nums = numerators(states, edges, d)
    rhs = {p: Polynomial() for p in states}
    rhs[SINGLETON] = x*d**2
    for p, a, b, delta in edges:
        rhs[p] += t**delta * nums[a]*nums[b]
    for p in states:
        if nums[p].get((0, 0)) or any(m[0] == 0 for m in nums[p]):
            raise AssertionError(("nonzero constant in x", p))
        if nums[p]*d != rhs[p]:
            raise AssertionError(("state identity", p, nums[p]*d-rhs[p]))
    seen = []
    fractions = []
    for masks, (num, den) in distribution_table():
        for forb in masks:
            total = d + sum(nums[p] for p in states if not forb & p.triples)
            if total*den != num*d:
                raise AssertionError(("table", forb, total*den-num*d))
        if any(num*other_den == other_num*den for other_num, other_den in fractions):
            raise AssertionError(("duplicate claimed class", masks))
        fractions.append((num, den))
        seen.extend(masks)
    if sorted(seen) != [m for m in range(64) if m.bit_count() >= 3]:
        raise AssertionError("incomplete set of forbidden masks")
    print(f"{len(seen)} forbidden sets, {len(fractions)} distinct distributions")
    print(f"{len(states)} states, {len(edges)} transitions, {len(seen)} forbidden sets,"
          f" {len(fractions)} distinct rational distributions. All identities passed.")


def direct_row(n, masks):
    rows = {mask: Counter() for mask in masks}
    patterns = list(permutations((0, 1, 2)))
    pattern_bit = {p: 1 << i for i, p in enumerate(patterns)}
    indices = list(combinations(range(n), 3))
    for perm in permutations(range(n)):
        present = 0
        for i, j, k in indices:
            a, b, c = perm[i], perm[j], perm[k]
            ranks = ((a > b) + (a > c), (b > a) + (b > c), (c > a) + (c > b))
            present |= pattern_bit[ranks]
            if present.bit_count() > 3:
                break
        if present.bit_count() <= 3:
            descent_count = sum(a > b + 1 for a, b in zip(perm, perm[1:]))
            for mask in masks:
                if present & mask == 0:
                    rows[mask][descent_count] += 1
    return rows


def coefficient(poly, degree, t):
    return sum(int(c) * t**j for (i, j), c in poly.items() if i == degree)


def check_permutations():
    limit = 8
    masks = [m for m in range(64) if m.bit_count() >= 3]
    brute = [direct_row(n, masks) for n in range(limit + 1)]
    table = distribution_table()
    for t in range(limit + 1):
        for group, (numerator, denominator) in table:
            if coefficient(denominator, 0, t) != 1:
                raise AssertionError("denominator constant")
            values = []
            for n in range(limit + 1):
                total = coefficient(numerator, n, t) - sum(
                    coefficient(denominator, i, t) * values[n - i] for i in range(1, n + 1)
                )
                values.append(total)
                for m in group:
                    direct = sum(freq * t**d for d, freq in brute[n][m].items())
                    if total != direct:
                        raise AssertionError((n, m, t, total, direct))
    print("Every permutation at lengths 0 through 8 agrees for all 42 masks and t=0,...,8.")


if __name__ == "__main__":
    certify()
    check_permutations()
