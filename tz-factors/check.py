"""Stand-alone exact verification for the threshold on Hermitian factors."""
from collections import Counter
from itertools import product


# F4 with w=2 and w^2=w+1. All matrix entries below use this encoding.
M = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
bar = (0,1,3,2)


def zero(n):
    return [[0]*n for _ in range(n)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def plus(A, B):
    return [[x ^ y for x, y in zip(r, s)] for r, s in zip(A, B)]


def adj(A):
    return [[bar[x] for x in r] for r in zip(*A)]


def mul(A, B):
    C = []
    for row in A:
        out = [0]*len(B[0])
        for t, r in zip(row, B, strict=True):
            if t:
                for j, y in enumerate(r):
                    out[j] ^= M[t][y]
        C.append(out)
    return C


def reduce4(A):
    a = [row[:] for row in A]
    i = 0
    pivots = []
    for j in range(len(a[0])):
        k = next((l for l in range(i,len(a)) if a[l][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        inv = bar[a[i][j]]
        a[i] = [M[inv][x] for x in a[i]]
        for l, row in enumerate(a):
            if l != i and row[j]:
                table = M[row[j]]
                a[l] = [x ^ table[y] for x,y in zip(row,a[i])]
        pivots.append(j)
        i += 1
    return a, pivots


def rank(A):
    return len(reduce4(A)[1])


def inverse(A):
    n = len(A)
    r, p = reduce4([row+v for row,v in zip(A,eye(n))])
    assert p[:n] == list(range(n))
    return [row[n:] for row in r]


def rank2(words):
    basis = {}
    for x in words:
        while x:
            k = x.bit_length()
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def encode(A):
    return sum(x << (2*i) for i,x in enumerate(x for r in A for x in r))


def span(gens):
    cur = zero(len(gens[0]))
    yield cur
    for i in range(1, 1 << len(gens)):
        cur = plus(cur, gens[(i & -i).bit_length()-1])
        yield cur


def check_code(label, gens, T, d, exponent, quadratic=False):
    n = len(T)
    assert n == len(gens[0]) and rank(T) == n
    assert any(T[i][j] != (T[0][0] if i == j else 0) for i in range(n) for j in range(n))
    assert len(gens) == rank2(map(encode, gens)) == exponent
    for A in gens:
        assert adj(A) == A and adj(mul(A,T)) == mul(A,T)
    # Kernel of the binary-linear map S -> (HS-(HS)*)_H.
    def columns():
        for i, j, a in product(range(n), range(n), (1,2)):
            S = zero(n)
            S[i][j] = a
            word = 0
            for A in gens:
                B = mul(A,S)
                word = (word << (2*n*n)) | encode(plus(B, adj(B)))
            yield word
    dim = 2*n*n - rank2(columns())
    if quadratic:
        assert dim == 2
    counts = Counter(rank(A) for A in span(gens))
    assert counts[0] == 1 and min(r for r in counts if r) == d
    print(f"{label}, n = {n}, d = {d}, size = {sum(counts.values())}, "
          f"ranks = {dict(sorted(counts.items()))}, common adjoints = {2**dim}")


def border_core(m):
    # GF(2^m) in a polynomial basis, tensored with F4. The central
    # parameter is w. The shift is w^j times binary Frobenius, jm=1 mod 3.
    modulus = {2:0b111,4:0b10011,5:0b100101}[m]
    def times(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a >> m:
                a ^= modulus
        return c
    v = 1
    seen = set()
    for _ in range(2**m-1):
        seen.add(v)
        v = times(v,2)
    assert v == 1 and len(seen) == 2**m-1
    bits = [1 << i for i in range(m)]
    def trace(x):
        z = 0
        for _ in bits:
            z ^= x
            x = times(x,x)
        assert z in (0,1)
        return z
    def mat(f):
        return [[(f(x) >> i) & 1 for x in bits] for i in range(m)]
    G = [[trace(times(x,y)) for y in bits] for x in bits]
    S = mat(lambda z: times(z,z))
    w = 2 if m % 3 == 1 else 3
    X = [[M[w][z] for z in row] for row in S]
    assert mul(mul(adj(X),G),X) == G
    P = eye(m)
    for _ in bits:
        P = mul(P,X)
    assert P == [[2*x for x in r] for r in eye(m)]
    basis = []
    P = eye(m)
    for i in range(m):
        for y in bits:
            B = mul(G,mul(mat(lambda x: times(x,y)),P))
            basis.append(B if i == 0 else plus(B,adj(B)))
        P = mul(P,X)
    assert len(basis) == rank2(map(encode, basis))
    # The Hermitian generators are G times multiplication operators.
    # The inverse Gram factors ensure that U A is the product in one algebra.
    H = next(H for H in span(basis[:2*m]) if rank(H) == m-1)
    U = mul(mul(inverse(G),H),inverse(G))
    assert U == adj(U)
    rows,piv = reduce4(U)
    free, = sorted(set(range(m))-set(piv))
    h = [int(i == free) for i in range(m)]
    for i,j in enumerate(piv):
        h[j] = rows[i][free]
    assert not any(x for row in mul(U,[[x] for x in h]) for x in row)
    B = zero(m)
    block = inverse([[U[i][j] for j in piv] for i in piv])
    for ii,i in enumerate(piv):
        for jj,j in enumerate(piv):
            B[i][j] = block[ii][jj]
    assert adj(B) == B and mul(mul(U,B),U) == U
    return basis, U, B, h


def borders(m, distances):
    basis, U, B, h = border_core(m)
    n = m+1
    def lift(A,t):
        return [[0]+[bar[x]*t for x in h]] + [[t*x]+r for x,r in zip(h,A)]
    T = eye(n)
    T[0][1:] = [bar[x] for x in h]
    assert mul(T,T) == eye(n)
    for d in distances:
        k = n-d
        core = basis[:m*k]
        for A in span(core):
            C = lift(plus(A,B),1)
            assert n-rank(C) <= m-rank(plus(mul(U,A),eye(m))) <= k
        gens = [lift(A,0) for A in core]+[lift(B,1)]
        check_code("border",gens,T,d,m*k+1)


def rectangles():
    # F64 over F4 using z^3=z+1. No element of F4 is a root.
    assert all(M[M[t][t]][t] ^ t ^ 1 for t in range(4))
    def times(a,b):
        r = [0]*5
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                r[i+j] ^= M[x][y]
        for i in (4,3):
            r[i-2] ^= r[i]
            r[i-3] ^= r[i]
        return tuple(r[:3])
    def power4(x):
        y = times(x,x)
        return times(y,y)
    basis = eye(3)
    for a in [2,3]:
        generators = []
        for j,i,v in product(range(a-1),range(3),(1,2)):
            coeff = tuple(v*x for x in basis[i])
            X = [list(r) for r in zip(*(times(coeff, power4(x) if j else x) for x in basis))][:a]
            H = [[0]*a+r for r in X] + [r+[0]*3 for r in adj(X)]
            generators.append(H)
        T = [[M[2 if i < a else 3][x] for x in row] for i,row in enumerate(eye(a+3))]
        check_code("quadratic",generators,T,4,6*(a-1),True)


def exponents():
    count = 0
    strict = []
    for n in range(2,201):
        for d in range(1,n):
            k = n-d
            base = (n-1)*k+1
            split = max(min(r*r,r*(k+1))+(n-r)*max(k+1-r,0) for r in range(1,n//2+1))
            assert split == base
            assert all(n*(k//m+1) <= base for m in range(3,n+1,2) if n % m == 0)
            rect = [2*(n-a)*max(0,a+1-(d+1)//2) for a in range(n//2+1)]
            assert max(rect) == rect[-1]
            if rect[-1] > base:
                strict.append((n,d))
                assert rect[-1] == base+1 and rect.count(base+1) == 1
            assert max(rect[-1],base) < n*(k+1)
            count += 1
    assert strict == [(n,n-(1 if n%2 else 2)) for n in range(3,201)]
    print(f"through n = 200, parameter pairs = {count}, quadratic exceptions = {len(strict)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    exponents()
    check_code("distance one", [[[0,a],[a,b]] for a,b in [(0,1),(1,0)]], [[1,1],[0,1]], 1, 2)
    borders(2,[2])
    borders(4,[2,3,4])
    borders(5,[3,4,5])
    rectangles()
