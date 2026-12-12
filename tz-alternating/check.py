"""Exact checks for alternating factor rigidity. Python 3.10+, no packages."""
from collections import Counter
from itertools import combinations, product
from math import prod


def rank(rows, p):
    """Incremental elimination in the prime field."""
    basis = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            a = v[j] % p
            if not a:
                continue
            if j not in basis:
                c = pow(a, -1, p)
                basis[j] = [(x*c) % p for x in v]
                break
            v = [(x-a*y) % p for x, y in zip(v, basis[j])]
    return len(basis)


def alt(n, upper, p):
    H = [[0]*n for _ in range(n)]
    for (i, j), a in zip(combinations(range(n), 2), upper, strict=True):
        H[i][j], H[j][i] = a, (-a) % p
    return H


def multiplier_dimension(gens, p):
    # Unknowns are T_ab. Impose all (HT)_ii and (HT)_ij + (HT)_ji.
    n = len(gens[0])
    def equations():
        for H in gens:
            for i in range(n):
                for j in range(i, n):
                    row = [0]*(n*n)
                    for a in range(n):
                        row[n*a+j] += H[i][a]
                        if j != i:
                            row[n*a+i] += H[j][a]
                    yield row
    return n*n - rank(equations(), p)


def verify(label, p, gens, expected, mult, radical):
    n = len(gens[0])
    assert all(len(H) == n and all(len(row) == n for row in H) for H in gens)
    assert all(H[i][i] == 0 and (H[i][j]+H[j][i]) % p == 0
               for H in gens for i in range(n) for j in range(n))
    assert rank(([v for row in H for v in row] for H in gens), p) == len(gens)
    assert n-rank((r for H in gens for r in H), p) == radical
    def word(coeff):
        return [[sum(a*H[i][j] for a, H in zip(coeff, gens)) % p
                 for j in range(n)] for i in range(n)]
    hist = Counter()
    radicals = Counter()
    for c in product(range(p), repeat=len(gens)):
        H = word(c)
        s = rank(H, p)
        hist[s] += 1
        if s and label == "quadratic trace":
            # Canonical row space via elementary reduction determines the radical.
            rows = [row[:] for row in H]
            i = 0
            for j in range(n):
                idx = next((a for a in range(i, n) if rows[a][j]), None)
                if idx is None:
                    continue
                rows[i], rows[idx] = rows[idx], rows[i]
                t = pow(rows[i][j], -1, p)
                rows[i] = [x*t % p for x in rows[i]]
                for a in range(n):
                    if a != i:
                        rows[a] = [(x-rows[a][j]*y) % p for x, y in zip(rows[a], rows[i])]
                i += 1
            assert i == s
            radicals[tuple(map(tuple, rows[:i]))] += 1
    dim = multiplier_dimension(gens, p)
    assert hist == expected and p**dim == mult, (label, hist, dim)
    print(f"{label}, q = {p}, n = {n}, size = {sum(hist.values())}, "
          f"ranks = {dict(sorted(hist.items()))}, multipliers = {p**dim}, "
          f"common radical dimension = {radical}")
    if radicals:
        assert len(radicals) == p**4+p**2+1 and set(radicals.values()) == {p**2-1}
        def gl(n, q):
            return prod(q**n-q**i for i in range(n))
        count, rem = divmod(gl(6, p), 2*gl(3, p*p))
        assert not rem and count == {2: 55552, 3: 123845436}[p]
        print(f"radicals = {len(radicals)}, multiplicity = {p**2-1}, orbit size = {count}")


def trace_three(p):
    # Tr on Alt_3(E). E has basis 1,w with w^2=w+1 for p=2,
    # w^2=-1 for p=3. Each upper E-entry is tested on both basis vectors.
    assert p in (2, 3)
    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c + (1 if p == 2 else -1)*b*d) % p,
                (a*d+b*c+(p == 2)*b*d) % p)
    def tr(x):
        return (2*x[0]+(p == 2)*x[1]) % p
    basis = [(1, 0), (0, 1)]
    for i, j in combinations(range(3), 2):
        for c in basis:
            H = [[0]*6 for _ in range(6)]
            for a, x in enumerate(basis):
                for b, y in enumerate(basis):
                    z = tr(mul(c, mul(x, y)))
                    H[2*i+a][2*j+b] = z
                    H[2*j+b][2*i+a] = (-z) % p
            yield H


def binary_trace_code(n):
    # Santonastaso (27)-(28) at d=4 in orders five and six.
    poly = {5: 0b100101, 6: 0b1000011}[n]
    size = 1 << n
    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            a <<= 1
            if a >= size:
                a ^= poly
            b >>= 1
        return v
    powers = [1]
    for _ in range(size-1):
        powers.append(mul(2, powers[-1]))
    assert powers[-1] == 1 and set(powers) == set(range(1, size))
    def frob(a, i):
        for _ in range(i):
            a = mul(a, a)
        return a
    def tr(a):
        v = 0
        for i in range(n):
            v ^= frob(a, i)
        assert v in (0, 1)
        return v
    basis = [1 << j for j in range(n)]
    def form(a, b):
        def f(x):
            return mul(a, frob(x, 2)) ^ mul(frob(a, n-2), frob(x, n-2)) ^ mul(b, frob(x, 3))
        return [[tr(mul(f(x), y)) for y in basis] for x in basis]
    gens = [form(a, 0) for a in basis]
    if n == 6:
        zs = [powers[9*j] for j in range(3)]
        assert all(frob(z, 3) == z for z in zs)
        gens.extend(form(0, b) for b in zs)
    return gens


def bordered():
    for p, r in [(2, 3), (3, 3), (2, 5)]:
        total = 0
        full = 0
        for entries in product(range(p), repeat=r*(r-1)//2):
            A = alt(r, entries, p)
            for b in product(range(p), repeat=r):
                tall = A + [list(b)]
                square = [row + [(-x) % p] for row, x in zip(A, b)] + [list(b)+[0]]
                good = rank(tall, p) == r
                assert good == (rank(square, p) == r+1)
                full += good
                total += 1
        assert total == p**(r*(r+1)//2)
        print(f"border test, q = {p}, r = {r}, full = {full} of {total}")


def envelope():
    count = exceptional = 0
    for n in range(3, 201):
        for d in range(2, n, 2):
            count += 1
            k = n-d
            ordinary = (n-1)*k
            special = k == 2 and n % 4 == 2
            exceptional += special
            assert ordinary % 2 == 0
            best = 0
            for r in range(1, n//2+1):
                a = r*(r-1)+(n-r)*(k+1-r) if r <= k else r*(k+1)
                assert a <= ordinary
                if a == ordinary and r != 1:
                    assert k == 1 and n == 2*r+1
                best = max(best, a)
            assert best == ordinary
            for m in range(2, n+1):
                if n % m:
                    continue
                N = n//m
                delta = 2*((d+2*m-1)//(2*m))
                a = n*(N-delta+1) if delta <= N else 0
                if a >= ordinary:
                    assert special and m == 2 and a == 2*n
                best = max(best, a)
            assert best == (2*n if special else ordinary)
            assert best < n*(k+1)
    print(f"parameter pairs through n = 200, checked = {count}, exceptional = {exceptional}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    envelope()
    bordered()
    for p in (2, 3):
        verify("quadratic trace", p, list(trace_three(p)), {0: 1, 4: p**6-1}, p**2, 0)
    five = binary_trace_code(5)
    verify("maximum", 2, five, {0: 1, 4: 31}, 2, 0)
    padded = [[row + [0] for row in H] + [[0]*6] for H in five]
    verify("common line", 2, padded, {0: 1, 4: 31}, 128, 1)
    verify("maximum", 2, binary_trace_code(6), {0: 1, 4: 315, 6: 196}, 2, 0)
