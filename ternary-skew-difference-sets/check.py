"""Finite certificates for the Ding-Wang-Xiang and Ding-Pott-Wang classifications.

Run with Python 3.10 or later and install numpy, numba, and python-flint.
The default uses the CPU. Each of the eleven stages runs in its own process.
All certificate code and local dependencies are contained in this file.
The infinite implications are proved in the accompanying mathematical text.
"""

import linecache
from pathlib import Path
import subprocess
import sys
from types import ModuleType

SOURCES = {}

# check.py  (finite_base)
SOURCES['finite_base'] = r'''"""Verify the second-moment invariants in Ding–Wang–Xiang and Ding–Pott–Wang.

Requires NumPy and python-flint. Pass --gpu to also recompute every shift on CUDA.
Run without arguments for both new finite cases.
"""

import argparse
from collections import Counter

import numpy as np
from flint import fq_default_ctx


FAMILIES = ("Paley", "DY(+1)", "DY(-1)", "RT(+1)", "RT(-1)", "D7(+1)", "D7(-1)")
EXPECTED = {
    5: (242, 157, 152, 146, 161, 142, 182),
    7: (1093, 1415, 1457, 1422, 1464, 1395, 1429),
    9: (19682, 12797, 12477, 12641, 12470),
    11: (177146, 112300, 113510, 112344, 114830, 113169, 113345),
}
MOD = 786433
ROOT = pow(10, (MOD - 1) // 3, MOD)
assert ROOT != 1 and pow(ROOT, 3, MOD) == 1


def generate_sets(m):
    field = fq_default_ctx(3, m, "z")
    q = 3**m
    alpha = 3 ** ((m + 1) // 2)
    powers = [3**i for i in range(m)]
    sets = [np.zeros(q, dtype=np.int64) for _ in EXPECTED[m]]
    for index in range(1, q):
        digits = [(index // p) % 3 for p in powers]
        if next(d for d in digits if d) == 2:
            continue  # x and -x give the same square
        y = field(digits)**2
        dy_base, dy_shift = y**5 - y, y**3
        rt_base, rt_shift = y**(2*alpha + 3) - y, y**alpha
        images = [y, dy_base - dy_shift, dy_base + dy_shift,
                  rt_base + rt_shift, rt_base - rt_shift]
        if m % 3:
            d7_base, d7_shift = y**7 - dy_shift, y**5 + y
            images.extend([d7_base - d7_shift, d7_base + d7_shift])
        for mask, element in zip(sets, images, strict=True):
            vector = element.to_list()
            pos = sum(int(d) * p for d, p in zip(vector, powers, strict=True))
            mask[pos] = 1
    return sets


def transform(values, m, inverse=False):
    """Tensor Fourier transform on the m-fold product of the cyclic group of order 3."""
    omega = ROOT**2 % MOD if inverse else ROOT
    omega2 = omega**2 % MOD
    out = values.copy()
    for i in range(m):
        blocks = out.reshape(-1, 3, 3**i)
        a, b, c = [blocks[:, j, :].copy() for j in range(3)]
        blocks[:, 0, :] = (a + b + c) % MOD
        blocks[:, 1, :] = (a + omega*b + omega2*c) % MOD
        blocks[:, 2, :] = (a + omega2*b + omega*c) % MOD
    if inverse:
        out = out * pow(3**m, -1, MOD) % MOD
    return out


def quadratic_profile(mask, m, xp, overlap_counts=None):
    q = len(mask)
    assert 2*q < MOD  # weights 0, 1 or 2; inverse residues are the integer sums
    mask = xp.asarray(mask)
    ids = xp.arange(q, dtype=xp.int64)
    powers = xp.array([3**i for i in range(m)], dtype=xp.int64)
    digits = (ids[:, None] // powers) % 3
    minus = ((-digits % 3) * powers).sum(axis=1)
    assert int(mask[0]) == 0 and bool(xp.all(mask[1:] + mask[minus[1:]] == 1))
    reverse = transform(mask[minus], m)

    def intersections(weight):
        return transform(transform(mask * weight, m) * reverse % MOD, m, inverse=True)

    sizes = intersections(1)
    assert int(sizes[0]) == (q-1)//2 and bool(xp.all(sizes[1:] == (q-3)//4))
    if overlap_counts is not None:
        overlap_counts.append((q, int(sizes[0]), int(sizes[1]), len(sizes) - 1))
    matrices = xp.zeros((q, m, m), dtype=xp.int8)
    for i in range(m):
        for j in range(i + 1):
            weight = (digits[:, i] * digits[:, j]) % 3
            values = intersections(weight) % 3
            matrices[:, i, j] = values
            matrices[:, j, i] = values

    ranks = xp.zeros(q, dtype=xp.int64)
    for j in range(m):
        possible = (xp.arange(m) >= ranks[:, None]) & (matrices[:, :, j] != 0)
        which = xp.flatnonzero(possible.any(axis=1))
        if len(which) == 0:
            continue
        pivots = possible[which].argmax(axis=1)
        rows = ranks[which]
        matrices[which, rows], matrices[which, pivots] = (
            matrices[which, pivots].copy(), matrices[which, rows].copy())
        # Both nonzero elements of F_3 are their own inverse.
        factors = (matrices[which, :, j] * matrices[which, rows, j][:, None]) % 3
        factors[xp.arange(len(which)), rows] = 0
        matrices[which] = (matrices[which] -
                           factors[:, :, None] * matrices[which, rows][:, None, :]) % 3
        ranks[which] += 1
    return Counter(ranks[1:].tolist())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degrees", nargs="*", type=int, help="choose from 5, 7, 9, 11")
    parser.add_argument("--gpu", action="store_true", help="compare CUDA with exact CPU output")
    args = parser.parse_args()
    degrees = args.degrees or [9, 11]
    if any(m not in EXPECTED for m in degrees):
        parser.error("supported degrees are 5, 7, 9 and 11")
    if args.gpu:
        import cupy
    for m in degrees:
        observed = []
        overlap_counts = []
        for name, mask in zip(FAMILIES, generate_sets(m)):
            ranks = quadratic_profile(mask, m, np, overlap_counts)
            if args.gpu:
                assert quadratic_profile(mask, m, cupy) == ranks, (m, name)
            observed.append(ranks[m])
            print(f"m={m} {name} full rank {ranks[m]}", flush=True)
        assert tuple(observed) == EXPECTED[m] and len(set(observed)) == len(observed)
        if m == 11:
            assert len(overlap_counts) == 7 and len(set(overlap_counts)) == 1
            points, marked, overlap, shifts = overlap_counts[0]
            print(f"{len(overlap_counts)} patterns on {points:,} points")
            print(f"{marked:,} marked points in each pattern")
            print(f"{overlap:,} overlaps after each of the {shifts:,} nonzero shifts")


if __name__ == "__main__":
    main()
'''

# degree13.py  (degree13)
SOURCES['degree13'] = r'''"""Exact seven-family inequivalence certificate in degree 13. Standard library only."""
from itertools import combinations

Q = 3**13
# Each factor is in ascending coefficient order. Vectors are ternary encodings
# of the coefficients of 1,z,...,z^12 in F3[z]/(z^13-z+1).
CUBICS = [((2,2,0,1),(66081,198243,569607)),
          ((2,0,1,1),(297,750,19746)),
          ((2,1,1,1),(300,732,19719)),
          ((2,2,2,1),(67686,180297,575424))]
EXPECTED = {
    'Paley': [39,52,78,78,91,156],
    'DY(+1)': [52,65,78,78,78,78],
    'DY(-1)': [52,65,78,104,104,130],
    'RT(+1)': [52,52,78,78,104,117],
    'RT(-1)': [91,91,117,130,130,143],
    'D7(+1)': [65,78,91,91,104,117],
    'D7(-1)': [39,52,78,78,91,143],
}


def add(x, y, scalar=1):
    out, place = 0, 1
    while x or y:
        x,a = divmod(x,3)
        y,b = divmod(y,3)
        out += ((a+scalar*b)%3)*place
        place *= 3
    return out


def primitive_powers():
    # z^13=z-1. A cycle of length Q-1 certifies the field model.
    x = 1
    powers = []
    seen = bytearray(Q)
    for _ in range(Q-1):
        assert x and not seen[x]
        powers.append(x)
        seen[x] = 1
        top,x = divmod(3*x,Q)
        low = x%9
        x += ((low%3-top)%3 + 3*((low//3+top)%3))-low
    assert x == 1
    return powers


def invariant_spaces(powers):
    logarithms = {x:i for i,x in enumerate(powers) if any(x in b for _,b in CUBICS)}
    spaces = []
    product = [2,1]
    for f,basis in CUBICS:
        assert all(sum(c*x**i for i,c in enumerate(f))%3 for x in range(3))
        out = [0]*(len(product)+3)
        for i,c in enumerate(product):
            for j,d in enumerate(f):
                out[i+j] = (out[i+j]+c*d)%3
        product = out
        space = [0]
        for v in basis:
            test = 0
            for i,c in enumerate(f):
                test = add(test,powers[(logarithms[v]*(3**i))%(Q-1)],c)
            assert test == 0
            space += [add(x,v) for x in space]+[add(x,v,-1) for x in space]
        assert len(set(space)) == 27
        spaces.append(space)
    assert product == [2]+[0]*12+[1]
    paired = [{add(x,y) for x in a for y in b} for a,b in combinations(spaces,2)]
    assert len(paired) == 6 and all(len(u) == 3**6 for u in paired)
    return paired


def membership(powers, wanted):
    masks = {name:set() for name in EXPECTED}
    alpha = 3**7
    n = Q-1
    for e in range(0,n,2):
        y = powers[e]
        y3 = powers[3*e%n]
        y5 = powers[5*e%n]
        a = add(y5,y,-1)
        b = add(powers[(2*alpha+3)*e%n],y,-1)
        c = add(powers[7*e%n],y3,-1)
        u,v = powers[alpha*e%n],add(y5,y)
        images = [y,add(a,y3,-1),add(a,y3),add(b,u),add(b,u,-1),add(c,v,-1),add(c,v)]
        for name,value in zip(masks,images,strict=True):
            if value in wanted:
                masks[name].add(value)
    return masks


def main():
    powers = primitive_powers()
    spaces = invariant_spaces(powers)
    lines = [[(x,add(x,1),add(x,1,-1)) for x in u] for u in spaces]
    wanted = {a for block in lines for triple in block for a in triple}
    signatures = []
    for name,points in membership(powers,wanted).items():
        values = sorted(sum(all(a not in points for a in triple) for triple in block)
                        for block in lines)
        assert values == EXPECTED[name]
        signatures.append(tuple(values))
        print(name, *values)
    assert len(set(signatures)) == 7


if __name__ == '__main__':
    main()
'''

# check_direct.py  (check_direct)
SOURCES['check_direct'] = r'''"""Direct bit intersections for the Ree–Tits/Dickson examples. Standard library only."""
from argparse import ArgumentParser
from collections import Counter


def add(a, b, scalar=1):
    result = 0
    place = 1
    while a or b:
        a, x = divmod(a, 3)
        b, y = divmod(b, 3)
        result += ((x + scalar*y) % 3)*place
        place *= 3
    return result


def multiplicative_powers(m):
    # The full cycle test proves irreducibility and primitivity in this model.
    # The polynomial is X^m-X^j+1, so X^m=X^j-1.
    j = {9: 4, 11: 2, 13: 1}[m]
    q = 3**m
    powers = []
    current = 1
    for _ in range(q-1):
        powers.append(current)
        leading, shifted = divmod(3*current, q)
        current = add(shifted, 3**j + 2, leading)
    assert current == 1 and sorted(powers) == list(range(1,q))
    return powers


def construct(m, powers):
    order = len(powers)
    labels = ['Paley','DY(+1)','DY(-1)','RT(+1)','RT(-1)']
    if m % 3:
        labels += ['D7(+1)','D7(-1)']
    bitmaps = {label: bytearray((order + 8)//8) for label in labels}
    alpha = 3**((m+1)//2)
    for e in range(0, order, 2):
        def power(n):
            return powers[(n*e) % order]
        y = power(1)
        dy = add(power(5),y,-1)
        rt = add(power(2*alpha+3),y,-1)
        dy_cubic = power(3)
        rt_twist = power(alpha)
        values = [y,add(dy,dy_cubic,-1),add(dy,dy_cubic),add(rt,rt_twist),add(rt,rt_twist,-1)]
        if m % 3:
            d7 = add(power(7),dy_cubic,-1)
            linear = add(power(5),y)
            values += [add(d7,linear,-1),add(d7,linear)]
        for label, value in zip(labels,values,strict=True):
            bitmaps[label][value//8] |= 1 << (value%8)
    for label, bitmap in bitmaps.items():
        yield label,int.from_bytes(bitmap,'little')


def coordinates(m):
    q = 3**m
    all_bits = (1<<q)-1
    masks = []
    weights = []
    for i in range(m):
        step = 3**i
        start = (all_bits//((1 << (3*step))-1))*((1<<step)-1)
        masks.append((start,start<<step,start<<(2*step)))
        _,one,two = masks[-1]
        for j in range(i+1):
            _,j_one,j_two = masks[j]
            weights.append(((one & j_one) | (two & j_two),
                            (one & j_two) | (two & j_one)))
    return masks,weights


def translate(bitmap, t, masks):
    step = 1
    for zero,one,two in masks:
        t,digit = divmod(t,3)
        if digit == 1:
            bitmap = ((bitmap & (zero|one)) << step) | ((bitmap & two) >> (2*step))
        if digit == 2:
            bitmap = ((bitmap & (one|two)) >> step) | ((bitmap & zero) << (2*step))
        if not t:
            break
        step *= 3
    return bitmap


def rank(intersection, m, weights):
    matrix = [[0]*m for _ in range(m)]
    pos = 0
    for i in range(m):
        for j in range(i+1):
            positive,negative = weights[pos]
            entry = ((intersection & positive).bit_count() -
                     (intersection & negative).bit_count()) % 3
            matrix[i][j] = matrix[j][i] = entry
            pos += 1
    row = 0
    for col in range(m):
        pivot = next((i for i in range(row,m) if matrix[i][col]),None)
        if pivot is None:
            continue
        matrix[row],matrix[pivot] = matrix[pivot],matrix[row]
        for i in range(row+1,m):
            scale = matrix[i][col] * matrix[row][col] % 3
            if scale:
                for j in range(col,m):
                    matrix[i][j] = (matrix[i][j] - scale*matrix[row][j]) % 3
        row += 1
    return row


def directions(m, powers, all_directions):
    if all_directions:
        for t in range(1,3**m):
            yield t,1
        return
    # Frobenius permutes every set, and hence preserves these ranks.
    n = len(powers)
    seen = bytearray(n)
    for e,t in enumerate(powers):
        if seen[e]:
            continue
        j = e
        count = 0
        while not seen[j]:
            seen[j] = 1
            j = 3*j % n
            count += 1
        assert j == e
        yield t,count


def check(m, all_directions):
    q = 3**m
    powers = multiplicative_powers(m)
    axes,weights = coordinates(m)
    shifts = list(directions(m,powers,all_directions))
    assert sum(count for t,count in shifts) == q-1
    full_ranks = []
    for label,bitmap in construct(m,powers):
        assert not bitmap & 1 and bitmap.bit_count() == (q-1)//2
        negatives = [powers[(i+(q-1)//2)%(q-1)] for i in range(q-1)]
        word = bitmap.to_bytes((q+7)//8,'little')
        def member(i):
            return (word[i//8] >> (i%8)) & 1
        assert all(member(t) + member(u) == 1 for t,u in zip(powers,negatives))
        histogram = Counter()
        for t,count in shifts:
            both = bitmap & translate(bitmap,t,axes)
            assert both.bit_count() == (q-3)//4
            histogram[rank(both,m,weights)] += count
        full_ranks.append(histogram[m])
        print(f'{m} {label} {sorted(histogram.items())}',flush=True)
    assert len(set(full_ranks)) == len(full_ranks)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('degree',type=int,choices=(9,11,13))
    p.add_argument('--all-directions',action='store_true',help='check every translate separately')
    args = p.parse_args()
    check(args.degree,args.all_directions)
'''

# base_automorphisms.py  (base_automorphisms)
SOURCES['base_automorphisms'] = r'''"""Certify the exact linear stabilizers of six constructions at degrees 5 and 7."""
from collections import Counter, defaultdict
from check_direct import add, construct, coordinates, translate


def primitive_powers(degree):
    q = 3**degree
    j = {5: 1, 7: 2}[degree]
    values = []
    current = 1
    for _ in range(q-1):
        values.append(current)
        leading, shifted = divmod(3*current, q)
        current = add(shifted, 3**j + 2, leading)
    assert current == 1 and len(set(values)) == q-1 and 0 not in values
    return values


def point_colors(bitmap, degree, masks):
    n = 3**degree
    shifts = [translate(bitmap, t, masks) for t in range(n)]
    colors = []
    for t, shift in enumerate(shifts):
        pair = bitmap & shift
        histogram = Counter((pair & third).bit_count() for third in shifts)
        colors.append(((bitmap >> t) & 1, tuple(sorted(histogram.items()))))
    return colors


def count_maps(colors, degree):
    classes = defaultdict(list)
    for t, color in enumerate(colors):
        classes[color].append(t)
    # Lists of images follow ternary order in the fixed polynomial basis.
    maps = [[0]]
    for i in range(degree):
        point = 3**i
        extensions = []
        for image in maps:
            for y in classes[colors[point]]:
                if y in image:
                    continue
                full = image + [add(v,y) for v in image] + [add(v,y,-1) for v in image]
                if all(colors[t] == colors[v] for t,v in enumerate(full)):
                    extensions.append(full)
        maps = extensions
    return len(maps)


def main():
    for degree in (5,7):
        powers = primitive_powers(degree)
        masks, _ = coordinates(degree)
        for label, bitmap in construct(degree, powers):
            if label == 'Paley':
                continue
            colors = point_colors(bitmap, degree, masks)
            count = count_maps(colors, degree)
            assert count == degree
            print('degree', degree, label, 'linear automorphisms', count, flush=True)


if __name__ == '__main__':
    main()
'''

# graded_check.py  (graded_check)
SOURCES['graded_check'] = r'''"""Uniform finite certificate for the degree-m Ding–Yuan signed moment equations.

The clipping argument in graded-attack.md reduces all symbolic configurations to
odd degrees through 21. All returned entries are in F_3, up to a common sign.
"""
from functools import lru_cache
from itertools import combinations_with_replacement


def square_matrix_product(left, right):
    columns = list(zip(*right))
    return tuple(tuple(sum(a*b for a, b in zip(row, col)) % 3 for col in columns)
                 for row in left)


def carry_matrices(s):
    f = (0, -1, 0, s, 0, 1)
    square = tuple(sum(f[i]*f[k-i] for i in range(len(f)) if 0 <= k-i < len(f))
                   for k in range(11))
    coeff = ((1,), f, square)
    return tuple(tuple(tuple(poly[1+3*d-c] % 3 if 0 <= 1+3*d-c < len(poly) else 0
                             for d in range(5)) for c in range(5))
                 for poly in coeff)


def make_moment(s):
    matrices = carry_matrices(s)
    one = matrices[1]
    if square_matrix_product(square_matrix_product(one, one), one) != one:
        raise ArithmeticError("clipping of unmarked runs")
    identity = tuple(tuple(int(i == j) for j in range(5)) for i in range(5))

    @lru_cache(maxsize=None)
    def trace_word(word):
        current = identity
        for digit in word:
            current = square_matrix_product(current, matrices[digit])
        return sum(current[i][i] for i in range(5)) % 3

    def moment(word):
        if max(word) >= 3:
            return 0  # Consequence of the hypothesized Paley equivalence.
        marks = [i for i, d in enumerate(word) if d != 1]
        if not marks:
            return trace_word((1,) if len(word) % 2 else (1,1))
        # Cyclic rotations preserve trace. Enumerate rotations of the clipped
        # words so the cache remains small, also when two defects coincide.
        segments = []
        for i, start in enumerate(marks):
            gap = (marks[(i+1) % len(marks)]-start-1) % len(word)
            keep = 0 if gap == 0 else 2-gap%2
            segments.append((word[start],) + (1,)*keep)
        compressed = [sum(segments[i:] + segments[:i], ()) for i in range(len(segments))]
        return trace_word(min(compressed))

    return moment


def column(mom, tester, i, j):
    word = list(tester)
    word[i] += 1
    word[j] += 1
    return mom(word)


def verify(s):
    mom = make_moment(s)
    tests = 0
    for m in range(5, 22, 2):
        for r in range(3, m-1):
            tester = [1]*m
            tester[0] = 2
            for idx in (2,r,r+1):
                tester[idx] = 0
            target = column(mom, tester, 1, r)
            neighbor = column(mom, tester, 1, r+1)
            if not target or not neighbor or (target+s*neighbor) % 3:
                raise ArithmeticError(("relative signs", s,m,r,target,neighbor))
            for i,j in combinations_with_replacement(range(m), 2):
                if (i,j) not in ((1,r),(1,r+1)) and column(mom,tester,i,j):
                    raise ArithmeticError(("extra quadratic entry", s,m,r,i,j))
                tests += 1
        adjacent = [0,0]+[1]*(m-2)
        if not column(mom,adjacent,0,0) or column(mom,adjacent,m-1,0) or column(mom,adjacent,m-1,m-1):
            raise ArithmeticError(("adjacent support",s,m))
        tests += 3
    return tests


if __name__ == "__main__":
    for sign in (-1,1):
        print("coefficient of y^3 =", sign, "individual matrix-entry checks =", verify(sign))
'''

# rt_graded_check.py  (rt_graded_check)
SOURCES['rt_graded_check'] = r'''"""Uniform Ree–Tits quadratic moment certificate. Requires only Python 3."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial

TERMS = {
    -1: """00012:2 00111:2 00120:1 00201:2 00210:2 01002:2 01011:2 01020:2
           01101:2 01200:1 02001:1 02010:2 10002:2 10020:2 10101:1 10110:2
           10200:2 11001:1""",
    1:  """00021:1 00111:1 00120:2 00201:1 00210:1 01002:1 01101:1 01110:1
           01200:1 02001:2 02010:2 10011:1 10020:1 10101:2 10110:2 12000:2""",
}


def transfers(s):
    states = set(product(range(6), range(6), range(5)))
    edges = [[], [], []]
    adjacent = {x: set() for x in states}
    for digit in range(3):
        for a in range(digit+1):
            for b in range(digit+1-a):
                c = digit-a-b
                weight = factorial(digit)//(factorial(a)*factorial(b)*factorial(c)) * s**b * (-1)**c
                for old in states:
                    u,v,w = old
                    numerator = c+w+u-1
                    if numerator < 0 or numerator % 3:
                        continue
                    new = (v, a+numerator//3, 2*a+b)
                    if new in states:
                        edges[digit].append((old,new,weight))
                        adjacent[old].add(new)
    # A vertex in a closed walk is reachable from itself by a nonempty path.
    def on_cycle(x):
        seen = set()
        stack = list(adjacent[x])
        while stack:
            t = stack.pop()
            if t == x:
                return True
            if t not in seen:
                seen.add(t)
                stack.extend(adjacent[t])
        return False
    live = sorted(x for x in states if on_cycle(x))
    pos = {x:i for i,x in enumerate(live)}
    result = []
    for items in edges:
        rows = [dict() for _ in live]
        for a,b,value in items:
            if a in pos and b in pos:
                i,j = pos[a],pos[b]
                rows[i][j] = (rows[i].get(j,0)+value) % 3
        result.append(rows)
    return result


def multiply(A,B):
    out = []
    for row in A:
        result = {}
        for k,x in row.items():
            for j,y in B[k].items():
                result[j] = (result.get(j,0)+x*y) % 3
        out.append({j:v for j,v in result.items() if v})
    return out


def verify(s):
    basis = transfers(s)
    n = len(basis[0])
    ident = [{i:1} for i in range(n)]

    @lru_cache(maxsize=None)
    def word_product(word):
        if not word:
            return ident
        return multiply(word_product(word[:-1]),basis[word[-1]])

    if word_product((1,)*8) != word_product((1,)*4):
        raise ArithmeticError("baseline matrix period")
    weights = []
    for term in TERMS[s].split():
        digits, coefficient = term.split(":")
        w = tuple(map(int,digits))
        if len(w)!=5 or sum(w)!=3:
            raise ArithmeticError("invalid tester")
        weights.append((w,int(coefficient)))

    @lru_cache(maxsize=None)
    def weighted_window(idx):
        out = [dict() for _ in range(n)]
        for w, coefficient in weights:
            modified = list(w)
            for i in idx:
                modified[i] += 1
            if max(modified)>2:
                continue
            for i,row in enumerate(word_product(tuple(modified))):
                for j,v in row.items():
                    out[i][j] = (out[i].get(j,0)+coefficient*v) % 3
        return out

    checks = 0
    for m in range(9,28,2):
        for i,j in combinations_with_replacement(range(m),2):
            local = tuple(t for t in (i,j) if t<5)
            exterior = [1]*(m-5)
            for t in (i,j):
                if t>=5:
                    exterior[t-5] += 1
            if max(exterior)>2:
                trace = 0
            else:
                A = weighted_window(local)
                B = word_product(tuple(exterior))
                trace = sum(x*B[b].get(a,0) for a,row in enumerate(A)
                            for b,x in row.items()) % 3
            expected = int(i==j and i in (0,3))
            if trace != expected:
                raise ArithmeticError(("quadratic coefficient",s,m,i,j,trace,expected))
            checks += 1
    return n, len(weights), checks


if __name__ == "__main__":
    for sign in (-1,1):
        states, terms, checks = verify(sign)
        print("sign",sign,"live states",states,"tester terms",terms,"matrix-entry checks",checks)
'''

# dickson-seven.py  (dickson_seven)
SOURCES['dickson_seven'] = r'''"""Verify the two local moment constraints for Paley vs seventh Dickson sets."""
from functools import cache
from itertools import combinations_with_replacement


def matrices(sign):
    f = {1: -sign, 3: -1, 5: -sign, 7: 1}
    square = {}
    for r, a in f.items():
        for t, b in f.items():
            square[r+t] = square.get(r+t, 0) + a*b
    return [tuple(tuple(poly.get(1+3*j-i, 0) % 3 for j in range(7))
                  for i in range(7)) for poly in ({0: 1}, f, square)]


def multiply(a, b):
    columns = list(zip(*b))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) % 3
                       for col in columns) for row in a)


def check(sign):
    transfer = matrices(sign)
    identity = tuple(tuple(int(i == j) for j in range(7)) for i in range(7))

    @cache
    def product(digits):
        if not digits:
            return identity
        return multiply(product(digits[:-1]), transfer[digits[-1]])

    assert product((1,)*8) == product((1,)*2)
    # Upper triangular entries of the desired symmetric matrices. Off-diagonal
    # terms are counted twice when these matrices are evaluated as quadrics.
    tests = [
        ((1, 0, 0, 0, 2), -sign, {(1, 2): 1, (2, 2): -sign, (2, 3): 2}),
        ((0, 0, 0, 1, 2), -1, {(0, 2): 2*sign, (1, 2): 2}),
    ]
    count = 0
    for m in range(11, 29, 2):
        if m % 3 == 0:
            continue
        for prefix, scalar, expected in tests:
            for i, j in combinations_with_replacement(range(m), 2):
                digits = list(prefix) + [1]*(m-len(prefix))
                digits[i] += 1
                digits[j] += 1
                entry = 0
                if max(digits) <= 2:
                    a = product(tuple(digits))
                    entry = sum(a[k][k] for k in range(7)) % 3
                assert (scalar*entry - expected.get((i,j), 0)) % 3 == 0, (m, i, j)
                count += 1
    return count


if __name__ == '__main__':
    print('dickson 7 signs 2 moment entries', sum(check(s) for s in (1, -1)))
'''

# quartic_local.py  (quartic_local)
SOURCES['quartic_local'] = r'''"""Verify local quartic annihilators at every odd degree by carry potentials."""
from itertools import product
import numpy as np
from graded_check import carry_matrices
from rt_graded_check import transfers


def matrices(family, sign):
    if family == 'DY':
        return np.asarray(carry_matrices(-sign),dtype=np.int16)
    sparse = transfers(sign)
    n = len(sparse[0])
    out = np.zeros((3,n,n),dtype=np.int16)
    for digit,rows in enumerate(sparse):
        for i,row in enumerate(rows):
            for j,value in row.items():
                out[digit,i,j] = value
    return out


def tight(mats):
    n = mats.shape[1]
    level = np.zeros(n,dtype=np.int32)
    for _ in range(n+1):
        old = level.copy()
        for e,B in enumerate(mats):
            i,j = np.nonzero(B)
            np.minimum.at(level,j,level[i]+e-1)
        if np.array_equal(old,level):
            break
    for e,B in enumerate(mats):
        i,j = np.nonzero(B)
        assert np.all(level[j]-level[i] <= e-1)
    keep = np.asarray([(level[None,:]-level[:,None])==e-1 for e in range(3)])
    mats = mats*keep
    # A closed path uses only vertices within one strongly connected class.
    reach = np.eye(n,dtype=bool)|np.any(mats,axis=0)
    for j in range(n):
        reach |= reach[:,j,None] & reach[j,None,:]
    mats *= (reach & reach.T)[None,:,:]
    live = np.any(mats,axis=(0,1))
    return mats[:,live,:][:,:,live]


def algebra(generators):
    n = generators[0].shape[0]
    rows = {}
    queue = [np.eye(n,dtype=np.int16)]
    while queue:
        v = queue.pop().flatten()
        for i in sorted(rows):
            if v[i]:
                v = (v-v[i]*rows[i])%3
        pivot = np.flatnonzero(v)
        if len(pivot):
            i = pivot[0]
            v = v*v[i]%3
            rows[i] = v
            queue.extend(v.reshape(n,n)@a%3 for a in generators)
    return [v.reshape(n,n) for v in rows.values()]


def check(family, sign):
    B = tight(matrices(family,sign))
    ident = np.eye(B.shape[1],dtype=np.int16)
    if family == 'DY':
        relations = [{'211':1}, {'2101':1,'2020':-1,'1120':-sign}]
    else:
        relations = [{'220':1,'211':-sign,'202':-1,'112':sign,'022':1}]
        even_algebra = algebra([a@b%3 for a in B for b in B])
        assert len(even_algebra) == 53
    for terms in relations:
        w = len(next(iter(terms)))
        for tester in product(range(3),repeat=w):
            mat = np.zeros_like(ident)
            for word,c in terms.items():
                increments = tuple(map(int,word))
                assert sum(increments) == 4
                digits = [a+b for a,b in zip(tester,increments,strict=True)]
                if max(digits)>2:
                    continue
                piece = ident
                for e in digits:
                    piece = piece@B[e]%3
                mat = (mat+c*piece)%3
            if family=='DY':
                assert not np.any(mat)
            else:
                assert all(np.sum(mat*a.T)%3==0 for a in even_algebra)
    print(family,sign,'tight states',len(ident),'local relations',len(relations))
    if family == 'RT':
        check_alternating(B,sign)


def check_alternating(B,sign):
    # For a product of the augmented matrices, the top-right block inserts
    # one square at a site with alternating sign according to its offset.
    n = len(B[0])
    zero = np.zeros_like(B[0])
    augmented = [np.block([[-A,B[2] if e==0 else zero],[zero,A]])%3
                 for e,A in enumerate(B)]
    even = algebra([a@b%3 for a in augmented for b in augmented])
    assert len(even)==74
    odd = np.array([a@b%3 for a in even for b in augmented])
    for i,j in product(range(3),repeat=2):
        def part(position,increment):
            return B[position+increment] if position+increment < 3 else zero
        both_squares = part(i,2)@part(j,2)%3
        for marked,coefficient in [(part(i,2)@part(j,0),-1),
                                   (part(i,1)@part(j,1),sign)]:
            total = np.sum(odd[:,:n,n:]*marked.T,axis=(1,2))
            total += coefficient*np.sum(odd[:,n:,n:]*both_squares.T,axis=(1,2))
            assert np.all(total%3==0)
    print('RT',sign,'alternating quartic relations',2)


if __name__=='__main__':
    for family in ('DY','RT'):
        for s in (1,-1):
            check(family,s)
'''

# dy_quartic.py  (dy_quartic)
SOURCES['dy_quartic'] = r'''"""Exact certificate of the Ding--Yuan quartic kernel at every odd degree >= 9.

Run with Python, NumPy, Numba and python-flint. The local matrix units and the
finite residual ranks are computed over the field of three elements. A fixed
seed chooses test rows and only exact full rank is accepted.
"""

from itertools import product
import numpy as np
from numba import njit
from flint import nmod_mat


def carry_matrices(sign):
    polynomial = np.array([0, -1, 0, -sign, 0, 1], dtype=np.int16)
    coeffs = ([1], polynomial, np.convolve(polynomial, polynomial))
    raw = np.zeros((3, 5, 5), dtype=np.int16)
    for e, poly in enumerate(coeffs):
        for i, j in product(range(5), repeat=2):
            degree = 1 + 3 * j - i
            if 0 <= degree < len(poly):
                raw[e, i, j] = poly[degree] % 3
    level = np.array([0, 1, 1, 1, 2])
    jump = level[None, :] - level[:, None]
    for e, M in enumerate(raw):
        assert not np.any(M * (jump > e - 1))
        M *= jump == e - 1
    reach = np.eye(5, dtype=bool) | np.any(raw != 0, axis=0)
    for i in range(5):
        reach |= reach[:, i, None] & reach[i, None, :]
    raw *= (reach & reach.T)[None, :, :]
    unit = np.zeros((5, 5), dtype=np.int16)
    unit[0, 4] = 1
    assert np.array_equal(raw[2] @ raw[2] % 3, unit)
    assert np.array_equal(raw[1] @ unit % 3, 2 * unit)
    return raw


def verify_generators(B, sign):
    for relation in [
        ((1, (2, 1, 1)),),
        ((1, (2, 1, 0, 1)), (-1, (2, 0, 2, 0)), (-sign, (1, 1, 2, 0))),
    ]:
        for tester in product(range(3), repeat=len(relation[0][1])):
            total = np.zeros((5, 5), dtype=np.int16)
            for scale, alpha in relation:
                marked = [a + e for a, e in zip(alpha, tester)]
                if max(marked) > 2:
                    continue
                matrix = np.eye(5, dtype=np.int16)
                for digit in marked:
                    matrix = matrix @ B[digit] % 3
                total += scale * matrix
            assert not np.any(total % 3)


def digits(length):
    words = np.arange(3**length)
    values = words[:, None] // (3 ** np.arange(length)) % 3
    mask = 2 ** np.arange(length)
    return words, values.sum(1), (values == 1) @ mask, (values == 2) @ mask


def flint_matrix(A):
    return nmod_mat(*A.shape, A.ravel().tolist(), 3)


def singleton_columns(A):
    reduced, rank = flint_matrix(A).rref()
    if not rank:
        return set()
    rows = np.asarray(reduced.tolist()[:rank], dtype=np.int8)
    unit_rows = rows[np.count_nonzero(rows, axis=1) == 1]
    return set(np.flatnonzero(np.any(unit_rows, axis=0)))


def products(B, length):
    values = np.eye(len(B[0]), dtype=np.int16)[None, :, :]
    for _ in range(length):
        values = np.concatenate([values @ b % 3 for b in B])
    return values


def table_for(B, limit):
    table = np.zeros(2 * 3**limit, dtype=np.uint8)
    for length in range(3, limit + 1):
        words, weight, one, two = digits(length)
        mats = products(B, length)[:, 4, 0]
        for degree in range(1, 5):
            testers = words[weight == length - degree - 2]
            if len(testers) == 0:
                continue
            alphas = words[weight == degree]
            if degree == 4:
                omit = {
                    p * 3**i
                    for p, w in [(2 + 3 + 9, 3), (2 + 3 + 27, 4)]
                    for i in range(length - w + 1)
                }
                alphas = np.array([a for a in alphas if a not in omit])
            A = np.zeros((len(testers), len(alphas)), np.uint8)
            for j, a in enumerate(alphas):
                ok = (
                    two[a] & (one[testers] | two[testers])
                    | (one[a] | two[a]) & two[testers]
                ) == 0
                A[ok, j] = mats[testers[ok] + a]
            ids = np.array(sorted(singleton_columns(A)), dtype=int)
            table[3**length + alphas[ids]] = 1
    return table


@njit
def covers(table, lim, marks, gaps):
    n = len(marks)
    for start in range(n):
        if gaps[(start + n - 1) % n] < 2:
            continue
        # Enumerate an initial block margin, then recurse on the next marked site.
        for fir in range(min(lim - 1, gaps[(start + n - 1) % n] - 2) + 1):
            # cost[j] = smallest prior block overlap into preceding gap
            costs = np.full(n + 1, 10000)
            costs[0] = 0
            for j in range(n):
                if costs[j] == 10000:
                    continue
                adj = (start + j) % n
                prev = (adj + n - 1) % n
                low = fir if j == 0 else 0
                high = fir if j == 0 else min(lim - 1, gaps[prev] - 2 - costs[j])
                for left in range(low, high + 1):
                    pos = left
                    code = 0
                    for k in range(j, n):
                        a = (start + k) % n
                        if pos >= lim:
                            break
                        code += marks[a] * 3**pos
                        maxright = min(lim - 1 - pos, gaps[a] - 2)
                        if k + 1 == n:
                            maxright = min(maxright, gaps[a] - 2 - fir)
                        for right in range(maxright + 1):
                            if table[3 ** (pos + 1 + right) + code]:
                                costs[k + 1] = min(costs[k + 1], right)
                                break
                        pos += gaps[a] + 1
            if costs[n] != 10000:
                return True
    return False


def analyze(table, lim, cap):
    residual = {}
    grow = set()
    for marks in [(2, 2), (2, 1, 1), (1, 1, 1, 1)]:
        aa = np.array(marks)
        for gaps in product(range(cap + 1), repeat=len(marks)):
            if len(set(marks)) == 1 and any(
                gaps > gaps[i:] + gaps[:i] for i in range(1, len(marks))
            ):
                continue
            m = sum(gaps) + len(marks)
            if m % 2 == 0 or m < 9:
                continue
            if marks == (2, 1, 1) and gaps[0] == 0 and gaps[1] in (0, 1):
                continue
            if not covers(table, lim, aa, np.array(gaps)):
                residual.setdefault(m, []).append((marks, gaps))
                if max(gaps) >= cap - 1:
                    grow.add((marks, gaps))
    print(
        "resid",
        {m: len(a) for m, a in sorted(residual.items())},
        "long",
        len(grow),
        list(sorted(grow))[:15],
        flush=True,
    )
    assert grow == {((2, 2), (6, 17))}
    return residual


def test_ranks(B, sign, residual):
    w = 11
    words, weight, one, two = digits(w)
    testers = words[weight == w - 6]
    mats = products(B, w)[:, 4, 0]
    cols = []
    for offset in range(w - 7):
        a = 2 * (1 + 3**7) * 3**offset
        valid = (two[a] & (one[testers] | two[testers])) == 0
        col = np.zeros(len(testers), np.uint8)
        col[valid] = mats[testers[valid] + a]
        cols.append(col)
    assert 2 in singleton_columns(np.column_stack(cols))
    for m, rows in sorted(residual.items()):
        if m >= 19:
            assert rows == [((2, 2), (6, m - 8))]
            continue
        alphas = set()
        for marks, gaps in rows:
            word = sum(((a,) + (0,) * g for a, g in zip(marks, gaps)), ())
            alphas.update(word[i:] + word[:i] for i in range(m))
        a = np.array(sorted(alphas), dtype=np.int64)
        b2, b3 = 2 ** np.arange(m), 3 ** np.arange(m)
        ones, twos, codes = (a == 1) @ b2, (a == 2) @ b2, a @ b3
        split = m // 2
        left = products(B, split).transpose(0, 2, 1).reshape(-1, 25)
        right = products(B, m - split).reshape(-1, 25)
        accumulator = []
        rng = np.random.default_rng(8021 + m)
        for _ in range(24):
            candidates = rng.integers(0, 3, (50000, m), dtype=np.int16)
            for e in candidates[candidates.sum(axis=1) == m - 4]:
                u, v = (e == 1) @ b2, (e == 2) @ b2
                ok = (twos & (u | v) | (ones | twos) & v) == 0
                sums = e @ b3 + codes[ok]
                row = np.zeros(len(codes), np.uint8)
                row[ok] = (left[sums % 3**split] * right[sums // 3**split]).sum(1) % 3
                if np.any(row):
                    accumulator.append(row)
            if accumulator and flint_matrix(np.array(accumulator)).rank() == len(codes):
                break
        else:
            raise ValueError(("incomplete finite rank", sign, m, len(codes)))
        print("degree", m, "rank", len(codes), flush=True)


if __name__ == "__main__":
    limit, cap = 12, 17
    for s in (1, -1):
        B = carry_matrices(s)
        verify_generators(B, s)
        T = table_for(B, limit)
        print("sign", s, "tiles", T.sum(), flush=True)
        test_ranks(B, s, analyze(T, limit, cap))
'''

# d7_quartic.py  (d7_quartic)
SOURCES['d7_quartic'] = r'''"""Prove the seventh Dickson signed quartic kernel is zero in all admissible degrees.

Dependencies: NumPy, Numba, python-flint. All linear algebra is exact over F3.
The random seed selects rows only; a full computed rank certifies each finite case.
"""
from itertools import product
from math import prod

import numpy as np
from flint import nmod_mat
from numba import njit


def carry_matrices(sign):
    poly = {1:-sign, 3:-1, 5:-sign, 7:1}
    squared = {}
    for a, value in poly.items():
        for b, other in poly.items():
            squared[a+b] = (squared.get(a+b,0)+value*other)%3
    matrices = np.array([[[p.get(1+3*j-i,0)%3 for j in range(7)] for i in range(7)]
                         for p in ({0:1},poly,squared)],dtype=np.int16)
    level = np.array([-2,-1,-2,-1,0,-1,0])
    changes = level[None,:]-level[:,None]
    for digit in range(3):
        assert not np.any(matrices[digit]*(changes>digit-1))
        matrices[digit] *= changes==digit-1
    return matrices,level


def products(matrices,length):
    values = np.eye(7,dtype=np.int16)[None,:,:]
    for _ in range(length):
        values = np.concatenate([values@a%3 for a in matrices])
    return values


def digits(length):
    words = np.arange(3**length)
    components = (words[:,None]//(3**np.arange(length)))%3
    masks = 2**np.arange(length)
    return words,components.sum(1),(components==1)@masks,(components==2)@masks


def flint_matrix(a):
    return nmod_mat(*a.shape,a.ravel().tolist(),3)


def singleton_columns(a):
    reduced,rank = flint_matrix(a).rref()
    if rank==0:
        return set()
    rows = np.asarray(reduced.tolist()[:rank],dtype=np.int8)
    return set(np.flatnonzero(np.any(rows[np.count_nonzero(rows,axis=1)==1],axis=0)))


def check_guard(B,level):
    words,weight,_,_ = digits(5)
    mats = products(B,5)[words[weight==7]]
    bottom = np.flatnonzero(level==-2)
    top = np.flatnonzero(level==0)
    assert flint_matrix(mats[:,bottom,:][:,:,top].reshape(-1,4)).rank()==4
    # Prefix any number of digit ones. The whole minimum-level restriction
    # of B_1 is invertible, so every matrix unit remains in the span.
    assert flint_matrix(B[1][bottom,:][:,bottom]).rank()==2


def block_types(B,level):
    """Bits 0,1: preserve high row; 2,3: preserve low column; 4..7: central."""
    table = np.zeros(2*3**12+1,dtype=np.uint16)
    for w in range(1,12):
        ids,weight,one,two = digits(w)
        P = products(B,w)
        rev = sum((ids//3**i%3)*3**(w-1-i) for i in range(w))
        for start in (4,6,0,2):
            reverse = start in (0,2)
            if (w>9 if reverse else w>10):
                continue
            bit = (4,6,0,2).index(start)
            # Reversing all products and transposing turns a low ending
            # column into a high starting row for the reversed potential.
            mats = np.transpose(P[rev],(0,2,1)) if reverse else P
            grades = -level if reverse else level
            for r in range(min(w,4)+1):
                test = ids[weight==w-r]
                blocks = []
                candidates = {}
                offset = 0
                for degree in range(max(0,r-2),r+1):
                    ends = np.flatnonzero(grades-grades[start]==degree-r)
                    for a in ids[weight==degree]:
                        valid = ((two[a]&(one[test]|two[test]) | (one[a]|two[a])&two[test])==0)
                        col = np.zeros((len(test),len(ends)),np.uint8)
                        col[valid] = mats[test[valid]+a][:,start,ends]
                        if degree==r:
                            candidates[offset+np.flatnonzero(ends==start)[0]] = a
                        blocks.append(col)
                        offset += len(ends)
                units = singleton_columns(np.column_stack(blocks))
                good = [a for j,a in candidates.items() if j in units]
                good = np.array(good,dtype=int)
                if reverse:
                    good = rev[good]
                table[3**w+good] |= 1<<bit
        for r in range(min(w-2,4)+1):
            test = ids[weight==w-r-2]
            candidates = ids[weight==r]
            for c in (4,6):
                for a in (0,2):
                    A = np.zeros((len(test),len(candidates)),np.uint8)
                    for j,alpha in enumerate(candidates):
                        valid = ((two[alpha]&(one[test]|two[test]) | (one[alpha]|two[alpha])&two[test])==0)
                        A[valid,j] = P[test[valid]+alpha,c,a]
                    good = np.array(sorted(singleton_columns(A)),dtype=int)
                    table[3**w+candidates[good]] |= 1<<(4+2*(c==6)+(a==2))
    assert table[3**6]&15 == 15
    return table

@njit
def covered(table,marks,gaps):
    """Try every empty gap as the guard, both boundary states at each end."""
    k = len(marks)
    m = k+sum(gaps)
    for start in range(k):
        gap = gaps[(start+k-1)%k]
        if gap<5:
            continue
        spare = gap-5
        pad = min(spare,12)
        span = m-gap
        end = 2*pad+span
        word = np.zeros(end,dtype=np.int64)
        pos = pad
        for i in range(k):
            j = (i+start)%k
            word[pos] = marks[j]
            pos += 1+gaps[j]
        # Each entry stores the least number of leading gap positions used
        # before the first mark. A suffix uses the rest of the same gap.
        costs = np.full((end+1,4),9999,dtype=np.int64)
        for i in range(pad+1):
            costs[i,0] = costs[i,1] = pad-i
        for i in range(end):
            if costs[i].min()==9999:
                continue
            code, place = 0,1
            for j in range(i,min(end,i+11)):
                code += word[j]*place
                place *= 3
                mask = table[place+code]
                for state in range(4):
                    if mask>>state&1:
                        costs[j+1,state] = min(costs[j+1,state],costs[i,state])
                for c in range(2):
                    for a in range(2):
                        if mask>>(4+2*c+a)&1:
                            costs[j+1,2+a] = min(costs[j+1,2+a],costs[i,c])
        for z in range(pad+1):
            if min(costs[pad+span+z,2],costs[pad+span+z,3])+z<=spare:
                return True
    return False


def remaining(table):
    residual = {}
    checked = 0
    for marks in ((2,2),(1,1,2),(1,1,1,1)):
        for gaps in product(range(18),repeat=len(marks)):
            if len(set(marks))==1 and any(gaps>gaps[i:]+gaps[:i] for i in range(1,len(marks))):
                continue
            checked += 1
            m = sum(gaps)+len(marks)
            if m%6 not in (1,5):
                continue
            if covered(table,np.array(marks),np.array(gaps)):
                continue
            # Any long gap is replaced by 12..17 in its residue mod six.
            # Thus no failed pattern with such a gap may survive, even if
            # this compressed degree is below the theorem's lower limit.
            assert max(gaps)<12
            if m>7:
                word = tuple(y for a,g in zip(marks,gaps) for y in (a,)+(0,)*g)
                residual.setdefault(m,set()).update(word[j:]+word[:j] for j in range(m))
    assert checked==32337
    return residual


def finite_rank(B,m,words):
    alpha = np.array(sorted(words),dtype=np.int64)
    base3,base2 = 3**np.arange(m),2**np.arange(m)
    codes = alpha@base3
    one,two = (alpha==1)@base2,(alpha==2)@base2
    split = m//2
    left = products(B,split).transpose(0,2,1).reshape(-1,49)
    right = products(B,m-split).reshape(-1,49)
    rng = np.random.default_rng(429+m)
    rows = []
    for _ in range(12):
        for _ in range(max(1024,2*len(words))):
            while True:
                tester = rng.integers(0,3,size=m)
                if tester.sum()==m-4:
                    break
            a,b = (tester==1)@base2,(tester==2)@base2
            valid = ((b&(one|two) | (a|b)&two)==0)
            sums = tester@base3+codes[valid]
            v = np.zeros(len(words),np.uint8)
            v[valid] = (left[sums%3**split]*right[sums//3**split]).sum(1)%3
            if v.any():
                rows.append(v)
        if rows and flint_matrix(np.array(rows)).rank()==len(words):
            return
    raise AssertionError(('rank certificate incomplete',m,len(words)))


def main():
    for sign in (1,-1):
        B,level = carry_matrices(sign)
        check_guard(B,level)
        residual = remaining(block_types(B,level))
        print('sign',sign,'residual columns',{m:len(v) for m,v in sorted(residual.items())},flush=True)
        for m,words in sorted(residual.items()):
            finite_rank(B,m,words)
        print('sign',sign,'all residual ranks full',flush=True)


if __name__=='__main__':
    main()
'''

# d7_quintic.py  (d7_quintic)
SOURCES['d7_quintic'] = r'''"""Determine the seventh Dickson quintic kernels and distinguish both signs.

Dependencies: NumPy, Numba, python-flint. All linear algebra is exact over F3.
The random seed selects rows only; a full computed rank certifies each finite case.
The initial tiling routines extend the independently developed d7_quartic.py
certificate to degree five and to normalized quintic coefficients.
"""

from itertools import product

import numpy as np
from flint import nmod_mat
from numba import njit


def carry_matrices(sign):
    poly = {1: -sign, 3: -1, 5: -sign, 7: 1}
    squared = {}
    for a, value in poly.items():
        for b, other in poly.items():
            squared[a + b] = (squared.get(a + b, 0) + value * other) % 3
    matrices = np.array(
        [
            [[p.get(1 + 3 * j - i, 0) % 3 for j in range(7)] for i in range(7)]
            for p in ({0: 1}, poly, squared)
        ],
        dtype=np.int16,
    )
    level = np.array([-2, -1, -2, -1, 0, -1, 0])
    changes = level[None, :] - level[:, None]
    for digit in range(3):
        assert not np.any(matrices[digit] * (changes > digit - 1))
        matrices[digit] *= changes == digit - 1
    return matrices, level


def products(matrices, length):
    values = np.eye(7, dtype=np.int16)[None, :, :]
    for _ in range(length):
        values = np.concatenate([values @ a % 3 for a in matrices])
    return values


def digits(length):
    words = np.arange(3**length)
    components = (words[:, None] // (3 ** np.arange(length))) % 3
    masks = 2 ** np.arange(length)
    return (
        words,
        components.sum(1),
        (components == 1) @ masks,
        (components == 2) @ masks,
    )


def flint_matrix(a):
    return nmod_mat(*a.shape, a.ravel().tolist(), 3)


def singleton_columns(a):
    reduced, rank = flint_matrix(a).rref()
    if rank == 0:
        return set()
    rows = np.asarray(reduced.tolist()[:rank], dtype=np.int8)
    return set(
        np.flatnonzero(np.any(rows[np.count_nonzero(rows, axis=1) == 1], axis=0))
    )


def check_guard(B, level):
    words, weight, _, _ = digits(5)
    mats = products(B, 5)[words[weight == 7]]
    bottom = np.flatnonzero(level == -2)
    top = np.flatnonzero(level == 0)
    assert flint_matrix(mats[:, bottom, :][:, :, top].reshape(-1, 4)).rank() == 4
    # Prefix any number of digit ones. The whole minimum-level restriction
    # of B_1 is invertible, so every matrix unit remains in the span.
    assert flint_matrix(B[1][bottom, :][:, bottom]).rank() == 2


def block_types(B, level):
    """Bits 0,1: preserve high row; 2,3: preserve low column; 4..7: central."""
    table = np.zeros(2 * 3**12 + 1, dtype=np.uint16)
    for w in range(1, 12):
        ids, weight, one, two = digits(w)
        P = products(B, w)
        normalized_pivots = {23 * 3**z for z in range(w - 2)}  # digit word 212
        rev = sum((ids // 3**i % 3) * 3 ** (w - 1 - i) for i in range(w))
        for start in (4, 6, 0, 2):
            reverse = start in (0, 2)
            maximum_width = 9 if reverse else 10
            if w > maximum_width:
                continue
            bit = (4, 6, 0, 2).index(start)
            # Reversing all products and transposing turns a low ending
            # column into a high starting row for the reversed potential.
            mats = np.transpose(P[rev], (0, 2, 1)) if reverse else P
            grades = -level if reverse else level
            for r in range(min(w, 5) + 1):
                test = ids[weight == w - r]
                blocks = []
                candidates = {}
                offset = 0
                for degree in range(max(0, r - 2), r + 1):
                    ends = np.flatnonzero(grades - grades[start] == degree - r)
                    for a in ids[weight == degree]:
                        if degree == 5 and a in normalized_pivots:
                            continue
                        valid = (
                            two[a] & (one[test] | two[test])
                            | (one[a] | two[a]) & two[test]
                        ) == 0
                        col = np.zeros((len(test), len(ends)), np.uint8)
                        col[valid] = mats[test[valid] + a][:, start, ends]
                        if degree == r:
                            candidates[offset + np.flatnonzero(ends == start)[0]] = a
                        blocks.append(col)
                        offset += len(ends)
                units = singleton_columns(np.column_stack(blocks))
                good = [a for j, a in candidates.items() if j in units]
                good = np.array(good, dtype=int)
                if reverse:
                    good = rev[good]
                table[3**w + good] |= 1 << bit
        for r in range(min(w - 2, 5) + 1):
            test = ids[weight == w - r - 2]
            candidates = ids[weight == r]
            if r == 5:
                candidates = np.array(
                    [
                        a
                        for a in candidates
                        if a not in normalized_pivots
                    ],
                    dtype=int,
                )
            for c in (4, 6):
                for a in (0, 2):
                    A = np.zeros((len(test), len(candidates)), np.uint8)
                    for j, alpha in enumerate(candidates):
                        valid = (
                            two[alpha] & (one[test] | two[test])
                            | (one[alpha] | two[alpha]) & two[test]
                        ) == 0
                        A[valid, j] = P[test[valid] + alpha, c, a]
                    good = np.array(sorted(singleton_columns(A)), dtype=int)
                    table[3**w + candidates[good]] |= 1 << (4 + 2 * (c == 6) + (a == 2))
    assert table[3**6] & 15 == 15
    return table


@njit
def covered(table, marks, gaps):
    """Try every empty gap as the guard, both boundary states at each end."""
    k = len(marks)
    m = k + sum(gaps)
    for start in range(k):
        gap = gaps[(start + k - 1) % k]
        if gap < 5:
            continue
        spare = gap - 5
        pad = min(spare, 12)
        span = m - gap
        end = 2 * pad + span
        word = np.zeros(end, dtype=np.int64)
        pos = pad
        for i in range(k):
            j = (i + start) % k
            word[pos] = marks[j]
            pos += 1 + gaps[j]
        # Each entry stores the least number of leading gap positions used
        # before the first mark. A suffix uses the rest of the same gap.
        costs = np.full((end + 1, 4), 9999, dtype=np.int64)
        for i in range(pad + 1):
            costs[i, 0] = costs[i, 1] = pad - i
        for i in range(end):
            if costs[i].min() == 9999:
                continue
            code, place = 0, 1
            for j in range(i, min(end, i + 11)):
                code += word[j] * place
                place *= 3
                mask = table[place + code]
                for state in range(4):
                    if mask >> state & 1:
                        costs[j + 1, state] = min(costs[j + 1, state], costs[i, state])
                for c in range(2):
                    for a in range(2):
                        if mask >> (4 + 2 * c + a) & 1:
                            costs[j + 1, 2 + a] = min(costs[j + 1, 2 + a], costs[i, c])
        for z in range(pad + 1):
            if min(costs[pad + span + z, 2], costs[pad + span + z, 3]) + z <= spare:
                return True
    return False


def remaining(table):
    residual = {}
    for marks in ((1, 2, 2), (2, 1, 1, 1), (1, 1, 1, 1, 1)):
        for gaps in product(range(18), repeat=len(marks)):
            if len(set(marks)) == 1 and any(
                gaps > gaps[i:] + gaps[:i] for i in range(1, len(marks))
            ):
                continue
            m = sum(gaps) + len(marks)
            if m % 6 not in (1, 5) or m < 9:
                continue
            if marks == (1, 2, 2) and gaps[0] == 0 and gaps[2] == 0:
                continue
            if covered(table, np.array(marks), np.array(gaps)):
                continue
            # The shorter cap is sufficient to certify a tiling when it
            # succeeds. Check just its failed profiles at the longer cap.
            for extra in product(*[(0, 6) if g >= 12 else (0,) for g in gaps]):
                expanded = tuple(g + x for g, x in zip(gaps, extra))
                if any(extra) and covered(table, np.array(marks), np.array(expanded)):
                    continue
                residual.setdefault(sum(expanded) + len(marks), []).append(
                    (marks, expanded)
                )
    return residual


def rotations(word):
    return [word[i:] + word[:i] for i in range(len(word))]


def cyclic_word(marks, gaps):
    return tuple(digit for a, g in zip(marks, gaps) for digit in (a,) + (0,) * g)


def strip_large_gap(marks, gaps):
    cut = (gaps.index(max(gaps)) + 1) % len(marks)
    word = cyclic_word(marks[cut:] + marks[:cut], gaps[cut:] + gaps[:cut])
    return word[: -max(gaps)]


def secondary(B, m, orbits, maximum):
    """Isolate translates in a window bounded by one exterior matrix unit."""
    for w in range(7, min(maximum, m - 5) + 1):
        if not orbits:
            break
        words, weight, one, two = digits(w)
        testers = words[weight == w - 7]
        mapping = {}
        for orbit in orbits:
            for word in rotations(orbit):
                if not any(word[w:]):
                    mapping[sum(v * 3**i for i, v in enumerate(word[:w]))] = orbit
        codes = list(mapping)
        if not codes:
            continue
        matrices = products(B, w)[:, [4, 4, 6, 6], [0, 2, 0, 2]]
        columns = []
        for a in codes:
            valid = (
                two[a] & (one[testers] | two[testers])
                | (one[a] | two[a]) & two[testers]
            ) == 0
            values = np.zeros((len(testers), 4), dtype=np.uint8)
            values[valid] = matrices[testers[valid] + a]
            columns.append(values.ravel())
        A = np.column_stack(columns)
        codes = np.array(codes)
        active = np.ones(len(codes), bool)
        while np.any(active):
            units = singleton_columns(A[:, active])
            active_codes = codes[active]
            isolated = {mapping[active_codes[j]] for j in units}
            if not isolated:
                break
            orbits -= isolated
            active = np.array([mapping[a] in orbits for a in codes])
    return orbits


def finite_rank(B, m, words):
    alpha = np.array(sorted(words), dtype=np.int64)
    if len(alpha) <= 10 and np.all(alpha <= 1):
        # In degree 25 there are five translates of the equally spaced word.
        # The five complementary testers give an invertible circulant matrix.
        small = []
        for target in alpha:
            row = []
            for candidate in alpha:
                M = np.eye(7, dtype=np.int16)
                for digit in 1 - target + candidate:
                    M = M @ B[digit] % 3
                row.append(np.trace(M) % 3)
            small.append(row)
        if flint_matrix(np.array(small)).rank() == len(alpha):
            return
    base3, base2 = 3 ** np.arange(m), 2 ** np.arange(m)
    codes = alpha @ base3
    one, two = (alpha == 1) @ base2, (alpha == 2) @ base2
    split = m // 2
    left = products(B, split).transpose(0, 2, 1).reshape(-1, 49)
    right = products(B, m - split).reshape(-1, 49)
    rng = np.random.default_rng(429 + m)
    rows = []
    for _ in range(12):
        pool = rng.integers(0, 3, size=(max(20000, 30 * len(words)), m), dtype=np.int16)
        for tester in pool[pool.sum(axis=1) == m - 5]:
            a, b = (tester == 1) @ base2, (tester == 2) @ base2
            valid = (b & (one | two) | (a | b) & two) == 0
            sums = tester @ base3 + codes[valid]
            v = np.zeros(len(words), np.uint8)
            v[valid] = (left[sums % 3**split] * right[sums // 3**split]).sum(1) % 3
            if v.any():
                rows.append(v)
        if rows and flint_matrix(np.array(rows)).rank() == len(words):
            return
    raise AssertionError(("rank certificate incomplete", m, len(words)))


def sign_tests(B, sign):
    # Word 212 annihilates top moments against every local tester.
    for tester in product(range(3), repeat=3):
        digits = tuple(x + y for x, y in zip(tester, (2, 1, 2)))
        if max(digits) < 3:
            assert not np.any(B[digits[0]] @ B[digits[1]] @ B[digits[2]] % 3)

    def ones(k):
        M = np.eye(7, dtype=np.int16)
        for _ in range(k):
            M = M @ B[1] % 3
        return M

    assert np.array_equal(ones(8), ones(2))
    for m in (11, 13):
        values = []
        for head in ((), (0, 2), (0, 2, 0, 2)):
            M = np.eye(7, dtype=np.int16)
            for e in head:
                M = M @ B[e] % 3
            values.append(int(np.trace(M @ ones(m - len(head))) % 3))
        assert values == ([1, 2, 1] if sign == 1 else [2, 1, 1])


def main():
    for sign in (1, -1):
        B, level = carry_matrices(sign)
        sign_tests(B, sign)
        check_guard(B, level)
        residual = remaining(block_types(B, level))
        assert max(residual) == 29
        clusters = set()
        for rows in residual.values():
            for marks, gaps in rows:
                if max(gaps) >= 18:
                    assert sorted(gaps)[-2] < 18
                    clusters.add(strip_large_gap(marks, gaps))
        assert len(clusters) == 32 and max(map(len, clusters)) == 7
        # Degree 37 here represents separated linear words of span <=7
        # tested in windows of length <=10. Every m>=31 gives the same list.
        template = 37
        orbits = {min(rotations(c + (0,) * (template - len(c)))) for c in clusters}
        assert not secondary(B, template, orbits, 10)
        print("sign", sign, "all 32 unbounded clusters eliminated", flush=True)
        for m, rows in sorted(residual.items()):
            orbits = {min(rotations(cyclic_word(a, g))) for a, g in rows}
            orbits = secondary(B, m, orbits, 12)
            words = {word for orbit in orbits for word in rotations(orbit)}
            if words:
                finite_rank(B, m, words)
            print("degree", m, "finite rank", len(words), flush=True)


if __name__ == "__main__":
    main()
'''

# ree_rigidity.py  (ree_rigidity)
SOURCES['ree_rigidity'] = r'''"""Exact all-degree certificate for the Ree--Tits sign pair and its stabilizers.

Run from any directory with NumPy, Numba and python-flint available. The
companion files implement the full carry formula and the finite tiling DP.
"""
from functools import lru_cache
from itertools import combinations, product

import numpy as np

from dy_quartic import covers, digits, flint_matrix, singleton_columns

from quartic_local import algebra, matrices, tight


def small_matrices(s):
    up = np.array([[0,1,0],[0,0,1],[0,0,0]], dtype=np.int16)
    return np.array([up.T,np.diag([2,s%3,1]),s*up%3])


def verify_reduction(s):
    full = tight(matrices("RT",s))
    B = small_matrices(s)
    n = len(full[0])
    assert n==13
    direct = [np.block([[a,np.zeros((n,3),np.int16)],
                        [np.zeros((3,n),np.int16),b]]) for a,b in zip(full,B)]
    even = algebra([a@b%3 for a in direct for b in direct])
    for word in even:
        for a in direct:
            odd = word@a%3
            assert (np.trace(odd[:n,:n])-np.trace(odd[n:,n:]))%3==0
    X = np.zeros((3,3),dtype=np.int16)
    X[0,2] = 1
    Z = np.zeros_like(X)
    for d in range(3):
        assert np.array_equal(B[d+2] if d==0 else Z,s*(B[d]@X+X@B[d])%3)
    assert np.array_equal(B[2]@B[2]%3,X)
    assert np.array_equal(B[1]@X%3,2*X)
    assert np.array_equal(B[1]@B[1]%3,np.eye(3,dtype=np.int16))
    return B,len(even)


def bond_table(s,limit):
    table = np.zeros(2*3**limit,dtype=np.uint8)
    for width in range(3,limit+1):
        ids,weight,_,_ = digits(width)
        for degree in range(1,5):
            ids2 = ids[weight==width-degree-2]
            if not len(ids2):
                continue
            testers = ids2[:,None]//(3**np.arange(width))%3

            @lru_cache(None)
            def part(start,end,single):
                # The B matrices are weighted deterministic shifts. Between
                # two X insertions the transition must go from state 2 to 0.
                state = np.full(len(testers),2,dtype=np.int16)
                coeff = np.ones(len(testers),dtype=np.int16)
                for j in range(start,end):
                    e = testers[:,j] + int(j in single)
                    stay = np.where(state==0,2,np.where(state==1,s,1))
                    coeff = coeff*np.where(e==2,s,np.where(e==1,stay,1))%3
                    state = state+e-1
                    coeff[(state<0)|(state>2)|(e>2)] = 0
                return coeff*(state==0)

            cols,codes = [],[]
            for digit_count in range(degree%2,degree+1,2):
                for single in combinations(range(width),digit_count):
                    for bonds in combinations(range(width),(degree-digit_count)//2):
                        if not set(single).isdisjoint(bonds):
                            continue
                        code = sum(3**j for j in single)+2*sum(3**j for j in bonds)
                        coeff = np.ones(len(testers),dtype=np.int16)
                        cuts = (0,)+bonds+(width,)
                        for lo,hi in zip(cuts,cuts[1:]):
                            coeff = coeff*part(lo,hi,tuple(j for j in single if lo<=j<hi))%3
                        cols.append(coeff)
                        codes.append(code)
            A = np.column_stack(cols)
            for j in singleton_columns(A):
                table[3**width+codes[j]] = 1
    return table


def verify_cover(table,limit):
    failed = {}
    checked = 0
    for marks in ((1,1,1,1),(2,1,1)):
        for gaps in product(range(18),repeat=len(marks)):
            m = len(marks)+sum(gaps)
            if m<9 or m%2==0:
                continue
            if marks==(2,1,1):
                d = 1+gaps[1]
                if min(d,m-d)<=2:
                    continue
            elif any(gaps>gaps[i:]+gaps[:i] for i in range(1,len(marks))):
                continue
            checked += 1
            if not covers(table,limit,np.array(marks),np.array(gaps)):
                assert max(gaps)<16
                failed[m] = failed.get(m,0)+1
    assert (checked,failed)==(15695,{9:28,11:57})
    return checked


def local_line(B,s):
    alphas = [w for w in product(range(3),repeat=3) if sum(w)==4]
    rows = []
    for tester in product(range(3),repeat=9):
        if sum(tester)!=5:
            continue
        values = []
        for a in alphas:
            marked = [e+(a[j] if j<3 else 0) for j,e in enumerate(tester)]
            value = np.eye(3,dtype=np.int16)
            if max(marked)>2:
                values.append(0)
                continue
            for e in marked:
                value = value@B[e]%3
            values.append(int(np.trace(value)%3))
        rows.append(values)
    A = np.array(rows,dtype=np.int16)
    relation = np.array([1,s,0,-1,-s,1])
    assert flint_matrix(A).rank()==5 and np.all(A@relation%3==0)
    # The known polynomial belongs to every odd-degree kernel: after a
    # three-site prefix the exterior is an arbitrary even word.
    even = algebra([x@y%3 for x in B for y in B])
    for tester in product(range(3),repeat=3):
        total = np.zeros((3,3),dtype=np.int16)
        for a,scale in zip(alphas,relation):
            marked = [x+y for x,y in zip(a,tester)]
            if max(marked)>2:
                continue
            total += scale*(B[marked[0]]@B[marked[1]]@B[marked[2]])
        assert all(np.trace(total@r)%3==0 for r in even)


if __name__=="__main__":
    for sign in (1,-1):
        B,dimension = verify_reduction(sign)
        local_line(B,sign)
        table = bond_table(sign,12)
        n = verify_cover(table,12)
        print("sign",sign,"even algebra dimension",dimension,"configurations",n,
              "residual degrees 9 and 11 only; three-site relation rank 5",flush=True)
'''

# Independent five-dimensional illustration.
SOURCES['plane_control'] = r'''"""Standard-library check of the seven five-dimensional plane counts."""

from itertools import combinations, product


def main():
    q = 243
    places = tuple(3**i for i in range(5))
    digits = [tuple((x // p) % 3 for p in places) for x in range(q)]
    plus = [[sum(((a+b) % 3)*p for a,b,p in zip(u,v,places)) for v in digits] for u in digits]
    neg = [plus[x][x] for x in range(q)]

    # Encode powers of t modulo t^5-t+1. A cycle of length 242 proves
    # every nonzero residue is invertible, hence the ring is a field.
    powers = []
    x = 1
    for _ in range(q-1):
        powers.append(x)
        carry = x // 81
        x = plus[3*(x % 81)][3*carry + (-carry) % 3]
    assert x == 1 and set(powers) == set(range(1,q))

    sets = [set() for _ in range(7)]
    for i in range(0,q-1,2):
        y = powers[i]
        def power(exponent):
            return powers[(i*exponent) % (q-1)]
        dy = plus[power(5)][neg[y]]
        rt = plus[power(57)][neg[y]]
        seventh = plus[power(7)][neg[power(3)]]
        seventh_shift = plus[power(5)][y]
        values = (y, plus[dy][neg[power(3)]], plus[dy][power(3)],
                  plus[rt][power(27)], plus[rt][neg[power(27)]],
                  plus[seventh][neg[seventh_shift]], plus[seventh][seventh_shift])
        for marked,value in zip(sets,values):
            marked.add(value)

    for marked in sets:
        assert len(marked) == 121
        assert all(sum(plus[x][d] in marked for x in marked) == 60 for d in range(1,q))

    incidences = [[0]*q for _ in sets]
    total = 0
    for i,j in combinations(range(5),2):
        # One reduced row-echelon basis per direction. A coset has a
        # unique representative with zeros in its two pivot positions.
        free = [(r,k) for r,pivot in enumerate((i,j)) for k in range(pivot+1,5) if k != j]
        representatives = [n for n in range(q) if digits[n][i] == digits[n][j] == 0]
        for vals in product(range(3), repeat=len(free)):
            basis = [places[i],places[j]]
            for (r,k),v in zip(free,vals):
                basis[r] += v*places[k]
            u,v = basis
            offsets = [plus[a][b] for a in (0,u,neg[u]) for b in (0,v,neg[v])]
            for rep in representatives:
                plane = {plus[rep][d] for d in offsets}
                assert len(plane) == 9
                total += 1
                for marked,count in zip(sets,incidences):
                    if plane <= marked:
                        for point in plane:
                            count[point] += 1
    counts = [sum(value >= 2 for value in row) for row in incidences]
    assert total == 32670 and counts == [0,35,80,70,60,36,90]
    print('7 patterns on 243 points, 121 marked in each, 60 overlaps after every nonzero shift')
    print('points on two or more fully marked planes:', ', '.join(map(str,counts)))


if __name__ == '__main__':
    main()
'''

DEPENDENCIES = {
    "base_automorphisms": ("check_direct",),
    "quartic_local": ("graded_check", "rt_graded_check"),
    "ree_rigidity": ("dy_quartic", "quartic_local"),
}
STAGES = (
    ("finite_base", ("9", "11")),
    ("degree13", ()),
    ("base_automorphisms", ()),
    ("graded_check", ()),
    ("rt_graded_check", ()),
    ("dickson_seven", ()),
    ("quartic_local", ()),
    ("dy_quartic", ()),
    ("d7_quartic", ()),
    ("d7_quintic", ()),
    ("ree_rigidity", ()),
)


def execute_source(name, as_main=False):
    """Resolve bundled imports in memory, preserving the stage's normal entry point."""
    for dependency in DEPENDENCIES.get(name, ()):
        if dependency not in sys.modules:
            execute_source(dependency)
    filename = f"<bundled/{name}.py>"
    source = SOURCES[name]
    linecache.cache[filename] = (len(source), None, source.splitlines(True), filename)
    module_name = "__main__" if as_main else name
    module = ModuleType(module_name)
    module.__file__ = filename
    sys.modules[module_name] = module
    exec(compile(source, filename, "exec"), module.__dict__)


def run():
    if len(sys.argv) == 3 and sys.argv[1] == "--stage":
        stage = sys.argv[2]
        if stage not in dict(STAGES) and stage != "plane_control":
            raise SystemExit(f"Unknown stage {stage}.")
        if not __debug__:
            raise SystemExit("Stage assertions require Python without -O.")
        sys.argv = [stage, *dict(STAGES).get(stage, ())]
        execute_source(stage, as_main=True)
        return
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python check.py")
    path = str(Path(__file__).resolve())
    for index, (name, _) in enumerate(STAGES, 1):
        print(f"checking {index}/{len(STAGES)} {name}", flush=True)
        # Ignore environment flags that could disable the stage's exact checks.
        subprocess.run([sys.executable, "-E", path, "--stage", name], check=True)
    print("checking independent five-dimensional plane illustration", flush=True)
    subprocess.run([sys.executable, "-E", path, "--stage", "plane_control"], check=True)
    print("certificate stages passed 11 of 11")
    print("five-family comparisons verified 10 of 10")
    print("seven-family comparisons verified 21 of 21")


if __name__ == "__main__":
    run()
