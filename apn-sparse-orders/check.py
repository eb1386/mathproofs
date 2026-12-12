"""Exact finite checks of the gap choices, norms and four-mark divisor bound."""

from collections import Counter
from itertools import combinations
from math import gcd


def determinant(matrix):
    """Fraction-free elimination, including exact row pivoting."""
    matrix = [row.copy() for row in matrix]
    size = len(matrix)
    previous, sign = 1, 1
    for j in range(size - 1):
        pivot_row = next((i for i in range(j, size) if matrix[i][j]), None)
        if pivot_row is None:
            return 0
        if pivot_row != j:
            matrix[j], matrix[pivot_row] = matrix[pivot_row], matrix[j]
            sign = -sign
        pivot = matrix[j][j]
        for i in range(j + 1, size):
            for k in range(j + 1, size):
                top = pivot * matrix[i][k] - matrix[i][j] * matrix[j][k]
                assert top % previous == 0
                matrix[i][k] = top // previous
        previous = pivot
    return sign * matrix[-1][-1]


def norm(coefficients, monic):
    """Determinant of multiplication in Z[T]/(monic)."""
    degree = len(monic) - 1
    reduced = coefficients.copy()
    while len(reduced) > degree:
        top = reduced.pop()
        shift = len(reduced) - degree
        for i in range(degree):
            reduced[shift + i] -= top * monic[i]
    reduced += [0] * (degree - len(reduced))
    columns = []
    for _ in range(degree):
        columns.append(reduced)
        top = reduced[-1]
        reduced = [v - top * c for v, c in zip([0] + reduced[:-1], monic)]
    return abs(determinant(columns))


def fifth_grid(points, signs, n, r):
    gaps = [(points[(i + 1) % 4] - p) % n for i, p in enumerate(points)]
    a, b, c, d = sorted(range(4), key=gaps.__getitem__)
    if gaps[a] == 1 and gaps[b] <= 2:
        assert r*r < 1 << (n + 5)
        return "short gaps"
    opposite = (a - b) % 4 == 2
    if opposite:
        if (c - a) % 4 == 1:
            start, known = a, [0, 2, 3]
        else:
            start, known = d, [0, 1, 2]
        pos = [(points[(start+i) % 4] - points[start]) % n for i in range(4)]
        color = [signs[(start+i) % 4] for i in range(4)]
        grid = dict(zip(known, (0, 2, 3)))
        near = [5*pos[i] - n*grid[i] for i in known]
        assert r**10 <= 1 << (6*n + 20 - (max(near) - min(near)))
        other = next(i for i in range(4) if i not in grid)
        grid[other] = (10*pos[other] - min(near) - max(near) + n) // (2*n)
        indices = [grid[i] for i in range(4)]
    else:
        pos, color = points, signs
        indices = [0]
        for i in range(3):
            indices.append(indices[-1] + 1 + (i == d))
    offsets = [5*p - n*h for p, h in zip(pos, indices)]
    low = min(offsets)
    shifts = [v - low for v in offsets]
    width = max(shifts)
    if opposite:
        if r*r >= 1 << (n + 4):
            assert r**10 <= 1 << (7*n + 20 - 2*width)
    else:
        assert r**25 <= 1 << (15*n + 50 - width)

    coefficients = [0] * 5
    if n % 5:
        assert len(set(offsets)) == 4
        for sign, e in zip(color, shifts):
            coefficients[e % 5] += sign * (1 << (e // 5))
        z = pow(2, pow(5, -1, n), r)
        assert sum(c * pow(z, i, r) for i, c in enumerate(coefficients)) % r == 0
        result = norm(coefficients, [-2, 0, 0, 0, 0, 1])
        branch = "fifth root of two"
    else:
        for sign, h, e in zip(color, indices, shifts):
            assert e % 5 == 0
            coefficients[h % 5] += sign * (1 << (e // 5))
        x = 1 << (n // 5)
        assert sum(c * x**i for i, c in enumerate(coefficients)) % r == 0
        if sum(coefficients) == 0:
            if opposite:
                assert width == max(near) - min(near)
            result = norm(coefficients, [1, 1, 1, 1, 1])
            assert 0 < result <= 4**4 << (4*width//5)
            assert (x-1)*result % r == 0
            return ("opposite" if opposite else "adjacent") + ", linear factor"
        result = norm(coefficients, [-1, 0, 0, 0, 0, 1])
        branch = "fifth root of unity"
    assert 0 < result <= 4**5 << width
    assert result % r == 0
    return ("opposite" if opposite else "adjacent") + ", " + branch


def distance(a, b, n):
    return min((a-b) % n, (b-a) % n)


def four_terms():
    counts = Counter()
    for n in range(8, 33):
        mersenne = (1 << n) - 1
        for triple in combinations(range(1, n), 3):
            points = (0, *triple)
            for positive in range(1, 4):
                s, t = [p for j, p in enumerate(points) if j not in (0, positive)]
                if distance(0, points[positive], n) == distance(s, t, n):
                    continue
                signs = [1 if i in (0, positive) else -1 for i in range(4)]
                r = gcd(mersenne, sum(v * (1 << p) for v, p in zip(signs, points)))
                assert r**12 <= 1 << (7*n + 40)
                counts[fifth_grid(points, signs, n, r)] += 1
    print("dimensions = 8..32")
    print("anchored configurations =", sum(counts.values()))
    for branch, count in sorted(counts.items()):
        print(f"{branch} = {count}")


def low(n):
    return (7*n + 18) // 12


def high(n):
    return (3*n + 8) // 5


def mersenne(d):
    return (1 << d) - 1


def rotation3(d):
    return 1 + (1 << (d // 3)) + (1 << (2*d // 3))


def controls(limit):
    # A term whose eigenvalue lies in degree d would require
    # r | gcd(2^k - 1, (2^d - 1)(1 + 2^a)). Test the full gcd.
    pure = mixed = survivor = norm = 0
    for k in range(7, limit + 1):
        m = mersenne(k)
        for t in range(1, k):
            if k % t:
                continue
            q = 1 << t
            for a in range(1, k):
                pure += 1
                possible = gcd(m, (q - 1) * (1 + (1 << a)))
                if possible > 1 << low(k) and 2*a != k:
                    assert 2*t == k
                if k <= 4*t and possible > 1 << low(k+t):
                    assert 2*a == k and k in (2*t, 4*t) and t >= 3

            # Rotate the U factor in a mixed product to index zero.
            # Use all pairs, allowing a zero index and an arbitrary
            # element of the subfield, not just one of full degree t.
            for a, b in combinations(range(k), 2):
                mixed += 1
                possible = gcd(m, (q - 1)*((1 << a) + (1 << b) - 1))
                if possible <= 1 << low(k+t):
                    continue
                survivor += 1
                assert k in (2*t, 4*t) and (a, b) == (1, k//2)
                Q = 1 << (k//2)
                assert possible == (q - 1)*(Q + 1)
                assert rotation3(k//2)*(q - 1) < 1 << low(k+t)
                assert rotation3(t)*(Q + 1) < 1 << low(k+t)
                # To hit a conjugate of the norm from W x W, an
                # extra congruence on the order of the norm is required.
                for u, v in combinations(range(t), 2):
                    norm += 1
                    common = gcd(q - 1, (1 << u) + (1 << v) - 1)
                    assert common*(Q + 1) < 1 << low(k+t)
    print(f"k = 7..{limit}, pure tests = {pure}, mixed tests = {mixed}")
    print(f"mixed survivors = {survivor}, norm tests = {norm}, final survivors = 0")


def examples():
    # Enumerate every divisor directly for the twelve-dimensional example.
    n = 12
    old = min(3*n//4, 2*n//3+1)
    orders = [r for r in range((1 << high(n)) + 1, 1 << old)
              if mersenne(n) % r == 0]
    assert orders == [273, 315, 455]
    steps = [i for i in range(1, n//2+1) if gcd(n, i) == 1]
    assert steps == [1, 5]
    print(f"dimension {n}, previous threshold = {1<<old}, new threshold = {1<<high(n)}")
    print(f"additional orders = {orders}, Gold steps = {steps}")
    for r, expected in zip(orders, (66, 60, 63)):
        lengths = {}
        for a, b in combinations(range(n), 2):
            residue = ((1 << a) + (1 << b)) % r
            length = min(b-a, n-b+a)
            assert lengths.setdefault(residue, length) == length
        assert len(lengths) == expected
        print(f"order {r}, distinct residues = {len(lengths)}, unequal lengths sharing a residue = 0")
    assert (1 << 0)+(1 << 2) == 5 and (1 << 6)+(1 << 8) == 320
    assert 320 - 5 == 315
    print("2^0 + 2^2 = 5, 2^6 + 2^8 = 320, difference = 315, both lengths = 2")
    n = 60
    r = 139186674909
    assert mersenne(n) % r == 0 and 1 << high(n) < r < 1 << (2*n//3+1)
    print(f"dimension {n}, exponent {2*n//3+1} to {high(n)}, example order = {r}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    four_terms()
    controls(120)
    examples()
