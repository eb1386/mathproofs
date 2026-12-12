"""Exact binary-rank and projective-slope counts. Standard Python only."""
from math import gcd
from collections import Counter
from itertools import combinations


def binary_gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


def field(n):
    # Scan downward. Exclude every irreducible factor of degree at most n/2.
    for f in range((2 << n) - 1, 1 << n, -2):
        def mul(x, y):
            p = 0
            while x:
                if x & 1:
                    p ^= y
                x >>= 1
                y <<= 1
            while p.bit_length() > n:
                p ^= f << (p.bit_length() - n - 1)
            return p

        t = 2
        for _ in range(n // 2):
            t = mul(t, t)
            if binary_gcd(t ^ 2, f) != 1:
                break
        else:
            return mul, f
    raise ArithmeticError('no field found')


def inverse_table(mul, size):
    # Product of all field units is 1 in even characteristic.
    inv = [0] * size
    p = 1
    for x in range(1, size):
        inv[x] = p
        p = mul(x, p)
    assert p == 1
    for x in range(size - 1, 0, -1):
        inv[x] = mul(inv[x], p)
        assert mul(x, inv[x]) == 1
        p = mul(x, p)
    return inv


def nullity(columns):
    basis = [0] * len(columns)
    result = 0
    for col in columns:
        while col:
            i = col.bit_length() - 1
            if not basis[i]:
                basis[i] = col
                break
            col ^= basis[i]
        else:
            result += 1
    return result


def check(m):
    n, q, size = 2*m, 1 << m, 1 << (2*m)
    mul, modulus = field(n)
    inv = inverse_table(mul, size)
    sq = [mul(x, x) for x in range(size)]
    conj = list(range(size))
    for _ in range(m):
        conj = [sq[x] for x in conj]
    assert all(conj[conj[x]] == x for x in range(size))
    tag = [mul(conj[x], inv[x]) for x in range(size)]
    classes = Counter(tag[1:])
    assert len(classes) == q+1 and set(classes.values()) == {q-1}

    # All r = c v^(q+1) for one fixed projective coefficient class.
    # Each rank is computed on a binary basis, without enumerating slopes.
    columns = []
    for i in range(n):
        x = 1 << i
        columns.append((x ^ sq[x], sq[sq[x]] ^ conj[x]))
    ranks = Counter()
    kernels = [0] * size
    for r in range(1, size):
        dim = nullity([p ^ mul(r, t) for p, t in columns])
        assert 1 <= dim <= 4
        kernels[r] = 1 << dim
        ranks[tag[r]] += kernels[r] - 2

    # Compute the actual r = P(y)/Q(y) at every admissible slope.
    slopes = Counter()
    exact = Counter()
    for y in range(2, size):
        den = sq[sq[y]] ^ conj[y]
        if not den:
            continue
        r = mul(y ^ sq[y], inv[den])
        assert r != 0
        slopes[tag[r]] += 1
        exact[r] += 1
    assert all(kernels[r] == 2 + exact[r] for r in range(1, size))
    assert all(ranks[t] == slopes[t] for t in classes)
    bad = 1 << gcd(m-2, 4)
    assert sum(slopes.values()) == size - bad
    other = [slopes[t] for t in classes if t != 1]
    assert all((v-q+bad)**2 <= 144*q for v in other)
    assert all(v % 6 == 0 for v in other)
    assert slopes[1] == 4*q - bad - 4*(m % 2)
    survivors = [t for t in classes if not slopes[t]]
    assert len(survivors) == {3: 6, 5: 2}.get(m, 0)
    if m == 5:
        assert all(t != 1 and mul(sq[t], t) == 1 for t in survivors)
    print(f"m={m} q={q} modulus={modulus} classes={q+1} apn={len(survivors)} "
          f"slopes outside base class={min(other)}..{max(other)} "
          f"base={slopes[1]} largest kernel={max(kernels)}")
    if m in (5, 6):
        print(f"dimension {n}, working coefficients = {len(survivors)*(q-1)}")


def symmetry_test(m):
    """Regroup every pair of Frobenius positions independently of the proof."""
    q = 1 << m
    n = 2*m
    residues = {}
    for u, v in combinations(range(n), 2):
        r = ((1 << u) + (1 << v)) % (q+1)
        residues.setdefault(r, set()).add((u, v))
    assert residues.pop(0) == {(u, u+m) for u in range(m)}
    assert max(map(len, residues.values())) == 2
    doubles = {frozenset(v) for v in residues.values() if len(v) == 2}
    def pair(i, j):
        return tuple(sorted((i % n, j % n)))
    expected = {frozenset({pair(i, i+1), pair(i+2, i+m)}) for i in range(n)}
    assert len(doubles) == n and doubles == expected
    units = [i for i in range(1, n) if gcd(i, n) == 1]
    for i in units:
        assert gcd(q+1, 1+(1 << i)) == (3 if m % 2 else 1)
    if m in (4, 5, 6, 100):
        print(f"dimension {n}, input order={q+1}, paired supports={n}, "
              f"EA classes={len(units)//2 + int(m == 5)}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    for m in range(3, 9):
        check(m)
    bound = 256 - (1 << gcd(8-2, 4)) - 12*16
    directions = 257*((bound+13)//14)
    assert (bound, directions) == (60, 1285)
    print(f"q = 256, analytic lower bounds: {bound} slopes, {directions} bad directions")
    for m in range(4, 101):
        symmetry_test(m)
