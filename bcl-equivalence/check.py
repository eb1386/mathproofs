"""Finite support, lift and scalar tests for the BCL equivalence argument."""
from math import gcd
from itertools import product


def support(m):
    for i in (1, m-1):
        viable = []
        for mask in range(1, 1 << m):
            T = {u for u in range(m) if mask >> u & 1}
            for u, v in product(range(m), repeat=2):
                if (v-u) % m in (0, -2*i % m):
                    continue
                if (u in T and v in T) != ((u-i) % m in T and (v+i) % m in T):
                    break
            else:
                viable.append(mask)
        assert viable == (list(range(1, 8)) if m == 3 else [1, 2, 4, 5, 8, 10, 15])
    print(m, "layers, support masks passing the zero-pattern test", viable)


def example(m, k, s):
    n = m*k
    q, h, M, D = 2**k, 2**s, 2**n-1, 2**m-1
    i = s*k % m
    j = (s-2*i*k) % n
    def pair(t):
        a = k*t % m
        return (1+2**t, (q**a+2**t*q**(m-a)) % M)
    d, e = pair(s)
    assert gcd(M, e-d) == D*(q-1)
    assert gcd(q-1, D) == 1
    assert (q**i-h) % D == (1-h*q**(m-i)) % D == 0
    if m == 4:
        assert (1+q**(m-i)) % D != 0
    assert tuple(u*h % M for u in pair(n-s)) == (d,e)
    assert tuple(u*q**i % M for u in pair(j)) == (e,d)
    assert {s,j,n-s,n-j} == {t for t in range(1,n)
                              if gcd(t,n)==1 and t % k in (s % k, -s % k)}
    assert len({s,j,n-s,n-j}) == 4
    assert {q**a % D for a in range(m)} == {1 << a for a in range(m)}


def common_dimensions():
    # An exit has no double-step order. Its nonzero root flag still matters.
    double3 = {0: 7, 1: None, 2: 1, 3: 3, 4: 3, 5: 3, 6: 3}
    double4 = {2: 6, 5: None, 8: 6, 11: 15, 14: 15}
    different_orders, one_exit, both_exit = [], [], []
    for t in range(1,211):
        if gcd(t,6) != 1:
            continue
        a, b = 4*t % 7, (6*t-1) % 15
        u, v = double3[a], double4[b]
        if u and v:
            different_orders.append(t)
            assert u != v
        elif u or v:
            one_exit.append(t)
        else:
            both_exit.append(t)
            # The ratio is in the image of the exponent difference exactly
            # when the new phase has order one.
            assert 7 // gcd(7, a-1) == 1
            assert 15 // gcd(15, b) == 3
    assert (len(different_orders), len(one_exit), both_exit) == (48, 20, [121, 191])
    print("common dimensions, 70 admissible residues, 48 different orders, 20 single exits, 2 double exits")
    def phi(n):
        return sum(gcd(j,n) == 1 for j in range(n))
    for t in (1,5,121):
        a, b = phi(4*t), phi(3*t)
        assert a == b == 2*phi(t)
        print(f"dimension {12*t}, classes = {a} + {b} = {a+b}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for m in (3,4):
        support(m)
        cases = 0
        for k in range(3,101):
            if gcd(m,k) != 1:
                continue
            for s in range(1,m*k):
                if gcd(s,m*k) == 1:
                    example(m,k,s)
                    cases += 1
        print(m, "layers, exponent/normalization checks through k=100", cases)
    common_dimensions()
