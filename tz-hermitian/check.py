"""Exact finite checks for Hermitian rank counts and simultaneous adjoints.
Python 3.10+, no packages. This confirms examples, not the universal proof.
"""
from collections import Counter
from itertools import product
from math import comb

# F4 = {0,1,w,1+w}, w^2=w+1. Binary digits are coefficients.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
bar = (0,1,3,2)


def zero(n):
    return [[0]*n for _ in range(n)]


def polar_rank(a):
    basis = {}
    for row in a:
        r = list(row)
        for i in range(len(r)):
            if not r[i]:
                continue
            if i not in basis:
                basis[i] = [M[bar[r[i]]][u] for u in r]
                break
            r = [x ^ M[r[i]][y] for x, y in zip(r, basis[i])]
    return len(basis)


def ht_is_hermitian(h, t):
    n = len(h)
    a = zero(n)
    for i, j, k in product(range(n), repeat=3):
        a[i][j] ^= M[h[i][k]][t[k][j]]
    return all(a[i][j] == bar[a[j][i]] for i,j in product(range(n), repeat=2))


def adjoints(gens):
    """Solve HT = T*H on all generators by binary row reduction."""
    n = len(gens[0])
    pivots = {}
    for h in gens:
        for i in range(n):
            for j in range(i, n):
                eq = [0, 0]
                for k in range(n):
                    for b in (0,1):
                        x = M[h[i][k]][1 << b]
                        y = bar[M[h[j][k]][1 << b]]
                        for d in (0,1):
                            if x >> d & 1:
                                eq[d] ^= 1 << (2*(k*n+j)+b)
                            if y >> d & 1:
                                eq[d] ^= 1 << (2*(k*n+i)+b)
                for u in eq:
                    while u:
                        i0 = u.bit_length()-1
                        if i0 not in pivots:
                            pivots[i0] = u
                            break
                        u ^= pivots[i0]
    nullity = 2*n*n - len(pivots)
    assert nullity > 0
    return 1 << nullity


def rank_counts(gens):
    n = len(gens[0])
    a = zero(n)
    counts = Counter({0:1})
    # Consecutive binary reflected Gray words differ in one generator.
    for k in range(1, 1 << len(gens)):
        g = gens[(k & -k).bit_length()-1]
        for i,j in product(range(n),repeat=2):
            a[i][j] ^= g[i][j]
        counts[polar_rank(a)] += 1
    assert counts[0] == 1
    return counts


def diagonal_free(n):
    for i in range(n):
        for j in range(i+1,n):
            for c in (1,2):
                a = zero(n)
                a[i][j], a[j][i] = c, bar[c]
                yield a


def powers():
    p = [1]
    for _ in range(1022):
        x = p[-1] << 1
        p.append(x ^ (1033 if x >= 1024 else 0))
    assert set(p) == set(range(1,1024))
    return p


def five(extra):
    # GF(1024) = F2[g]/(g^10+g^3+1). Use the F4 basis 1,g,...,g^4.
    p = powers()
    w = p[341]
    assert w ^ 1 == p[682]
    values = [0]*1024
    for i,x in enumerate(p):
        values[x] = p[3*i % 1023]
        if extra:
            for e in (33,66,132):
                values[x] ^= p[i*e % 1023]
    vectors = [0]
    for i in range(5):
        vectors = [x ^ y for y in [0,p[i],p[341+i],p[682+i]] for x in vectors]
    assert len(set(vectors)) == 1024
    gens = []
    for bit in range(10):
        def f(x):
            return values[x] >> bit & 1
        def cross(x,y):
            return f(x) ^ f(y) ^ f(x^y)
        a = zero(5)
        for i in range(5):
            a[i][i] = f(p[i])
            for j in range(i):
                b = cross(p[i],p[j])
                c = cross(p[i],p[341+j])
                a[i][j] = (b << 1) | (b ^ c)
                a[j][i] = bar[a[i][j]]
        for r,x in enumerate(vectors):
            coords = [r >> (2*i) & 3 for i in range(5)]
            y = 0
            for i,j in product(range(5), repeat=2):
                y ^= M[M[bar[coords[i]]][a[i][j]]][coords[j]]
            assert y == f(x)
        gens.append(a)
    common = sum(values[x] == 0 for x in p[:341])
    assert common == (6 if extra else 0)
    return gens


def v2(x):
    assert x > 0
    return (x & -x).bit_length()-1


def verify(name, gens, d):
    n = len(gens[0])
    k = n-d
    assert all(h[i][j] == bar[h[j][i]] for h in gens
               for i,j in product(range(n), repeat=2))
    counts = rank_counts(gens)
    assert len(gens) > (n+1)*k
    assert min(set(counts)-{0}) == d
    for r in range(d, n+1):
        assert v2(counts[r]) == comb(r-d+1,2)
    number = adjoints(gens)
    assert number == 2
    print(f"{name}, size = {1<<len(gens)}, ranks = {dict(sorted(counts.items()))}, adjoints = {number}")
    return counts


def boundary():
    gens = []
    for j in (1,2):
        for c in (1,2):
            a = zero(3)
            a[0][j], a[j][0] = c, bar[c]
            gens.append(a)
    t = [[2,0,0],[0,3,0],[0,0,3]]
    assert all(ht_is_hermitian(h,t) for h in gens)
    assert rank_counts(gens) == {0:1,2:15}
    assert adjoints(gens) == 4
    print("boundary, size = 16, rank two = 15, rank three = 0, adjoints = 4")


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    boundary()
    for n in (3,4):
        verify(f"zero diagonal n = {n}",list(diagonal_free(n)),2)
    gold = five(False)
    other = five(True)
    assert verify("cube",gold,4) == {0:1,4:341,5:682}
    assert verify("norm perturbation",other,4) == {0:1,4:533,5:490}
    for dim in (7,8,9):
        verify(f"shortened to dimension {dim}",other[:dim],4)


if __name__ == "__main__":
    main()
