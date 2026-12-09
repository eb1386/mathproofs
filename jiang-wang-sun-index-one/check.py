"""Verify mixed-grid designs from triangle sides and the classical Hermitian unital."""

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def field_tables(p, polynomial):
    degree = len(polynomial) - 1
    order = p**degree
    digits = [[x // p**i % p for i in range(degree)] for x in range(order)]

    def pack(value):
        return sum(v % p * p**i for i, v in enumerate(value))

    def multiply(x, y):
        terms = [0] * (2 * degree - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                terms[i + j] += a * b
        for k in range(2 * degree - 2, degree - 1, -1):
            for i in range(degree):
                terms[k - degree + i] -= terms[k] * polynomial[i]
        return pack(terms[:degree])

    plus = [[pack([a+b for a, b in zip(x, y)]) for y in digits] for x in digits]
    times = [[multiply(x, y) for y in digits] for x in digits]
    require(all(len(set(row)) == order for row in times[1:]), "finite field test")
    return plus, times


def unital(t, plus, times):
    q = len(plus)
    require(q == t*t, "unital alphabet")
    conjugate = []
    for a in range(q):
        z = 1
        for _ in range(t):
            z = times[z][a]
        conjugate.append(z)
    basis = [((0, 1, 0), (1, 0, 0))]
    for x, y in product(range(q), repeat=2):
        if times[x][conjugate[x]] == plus[y][conjugate[y]]:
            basis.append(((x, y, 1), (1, conjugate[x], 0)))
    require(len(basis) == t**3 + 1, "number of Hermitian factors")
    return basis


def triangle(q):
    basis = []
    for i in range(3):
        for a in range(1, q):
            point, vertex = [0]*3, [0]*3
            point[(i+1) % 3], point[(i+2) % 3] = 1, a
            vertex[i] = 1
            basis.append((point, vertex))
    return basis


def build(plus, times, basis):
    q = len(plus)
    runs = list(product(range(q), repeat=3))

    def value(coef, r):
        a, b, c = (times[x][y] for x, y in zip(coef, r))
        return plus[plus[a][b]][c]

    return [bytes(q*value(a,r) + value(b,r) for r in runs) for a, b in basis]


def graph_check(q, cols):
    """Construct the graph from literal rows, then count all common neighbors."""
    rows = list(zip(*cols))
    neighbors = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in range(i):
            coarse_hits = sum(a//q == b//q for a, b in zip(row, rows[j]))
            same_level = any(a == b for a, b in zip(row, rows[j]))
            require((coarse_hits == 1) == same_level, "edge/coincidence mismatch")
            if coarse_hits == 1:
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
    t = isqrt(q)
    k = (t*t-1)*(t**3+1)
    lam, mu = t**4-t**3+t*t-2, t*t*(t*t-1)
    require(all(x.bit_count() == k for x in neighbors), "degree")
    for i, mask in enumerate(neighbors):
        for j in range(i):
            expected = lam if (mask >> j) & 1 else mu
            require((mask & neighbors[j]).bit_count() == expected, "common neighbors")
    print(f"row graph = ({len(rows)}, {k}, {lam}, {mu}), all {len(rows)*(len(rows)-1)//2} pairs checked")


def check(label, q, cols):
    n, m = q**3, len(cols)
    require(all(len(d) == n and max(d) < q*q for d in cols), "column dimensions")
    coarse = [[a//q for a in d] for d in cols]
    for i, d in enumerate(cols):
        for j, c in enumerate(coarse):
            if i != j:
                require(len({x*q+y for x,y in zip(d,c)}) == n, "ordered grid")
    require((m-1)**2 <= n < m*m, "integer upper bound is attained")
    scores = Counter(sum(c[0] == c[r] for c in coarse) for r in range(1,n))
    print(f"{label}: s={q}, runs={n}, factors={m}, ordered grids={m*(m-1)}, each cell occurs once")
    print("coarse matches with the first row =", sorted(scores.items()))
    if isqrt(n)**2 == n:
        require(scores == {1: m*(q-1), isqrt(q)+1: n-1-m*(q-1)}, "equality profile")
        if n <= 729:
            graph_check(q, cols)


def read_jws(path):
    # Table 1 is transposed. Its two stacked blocks each have nine rows of 32 entries.
    import logging
    from pypdf import PdfReader
    import re

    logging.getLogger("pypdf").setLevel(logging.ERROR)
    layout = PdfReader(path).pages[3].extract_text(extraction_mode="layout")
    body = re.split(r"Table\s+1\b", layout)[-1]
    body = re.split(r"Table\s+2\b", body)[0]
    halves = [list(map(int, line.split())) for line in body.splitlines()
              if all(x.isdecimal() for x in line.split()) and len(line.split()) == 32]
    require(len(halves) == 18, "published table layout")
    return [halves[i] + halves[i+9] for i in range(9)]


def moments(coarse, fine, factors):
    rows = coarse**2 * fine
    remaining = rows - 1 - factors * (coarse - 1)
    total = factors * coarse * (fine - 1)
    squared = factors * (fine - 1) * (factors + coarse - 1)
    return remaining, total, squared


def minimum_square_sum(count, total):
    low, high_count = divmod(total, count)
    return (count - high_count) * low**2 + high_count * (low + 1)**2


def check_moments():
    count, total, squared = moments(4, 4, 10)
    minimum = minimum_square_sum(count, total)
    require((count, total, squared, minimum) == (33, 120, 390, 444), "64-run obstruction")
    print(f"{total} matches across {count} rows: required square sum {squared}, minimum {minimum}")

    # Check the rectangular identity at every candidate width in a finite control grid.
    for coarse in range(2, 17):
        for fine in range(2, 17):
            size = coarse**2 * fine
            for factors in range(2, isqrt(size) + 3):
                count, total, squared = moments(coarse, fine, factors)
                factored = factors*(fine - 1)*(coarse - 1)*(size - (factors - 1)**2)
                require(count*squared - total**2 == factored, "rectangular factorization")

    # At eleven coarse and fine levels the real square-root bound allows 37 factors.
    count, total, squared = moments(11, 11, 37)
    minimum = minimum_square_sum(count, total)
    require(total**2 <= count*squared and squared < minimum, "integrality improves the bound")
    print(f"1331 runs, 37 factors: required square sum {squared}, minimum {minimum}")



def main():
    check_moments()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--paper-pdf", type=Path, help="Jiang, Wang and Sun 2025 publisher PDF")
    args = parser.parse_args()
    for p in (2, 3, 5):
        add, mul = field_tables(p, (0, 1))
        check("triangle", p, build(add, mul, triangle(p)))
    for t, p, modulus in ((2, 2, (1,1,1)), (3, 3, (1,0,1)), (4, 2, (1,1,0,0,1))):
        add, mul = field_tables(p, modulus)
        check("hermitian", t*t, build(add, mul, unital(t,add,mul)))
    if args.paper_pdf:
        check("jiang-wang-sun table 1", 4, read_jws(args.paper_pdf))


if __name__ == "__main__":
    main()
