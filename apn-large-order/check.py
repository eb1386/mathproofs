"""Exact order, rotation and polar-collision checks for quadratic APN graphs."""
from itertools import combinations
from math import gcd

N, M, MOD = 14, (1 << 14) - 1, 16427
R = 43


def verify():
    # A cycle of length 16383 through every nonzero residue exhibits the field.
    exp = []
    z = 1
    for _ in range(M):
        exp.append(z)
        z <<= 1
        if z > M:
            z ^= MOD
    assert z == 1 and set(exp) == set(range(1, M+1))
    log = [-1] * (M+1)
    for j, x in enumerate(exp):
        log[x] = j
    assert len({pow(2, j, R) for j in range(N)}) == N
    fibers = {}
    for i, j in combinations(range(N), 2):
        e = (1 << i) + (1 << j)
        if e % R:
            fibers.setdefault(e % R, set()).add(e)
        else:
            assert j-i == 7
    reps = ((130,), (136, 4608), (3, 132, 5120))
    assert len(fibers) == 42
    assert fibers == {E[0]*u % R: {e*u % M for e in E}
                      for E in reps for u in [1 << i for i in range(N)]}
    steps = []
    for E in reps:
        for e in E:
            i, j = [i for i in range(N) if (e >> i) & 1]
            if gcd(j-i, N) == 1:
                steps.append(min(j-i, N+i-j))
    assert sorted(steps) == [1, 3, 5]
    print("field modulus =", MOD, "gold steps =", sorted(steps))

    def polar(e, y):
        # (1+y)^e + 1 + y^e, as a field element, not a logarithm.
        return exp[e*log[1 ^ y] % M] ^ 1 ^ exp[e*log[y] % M]

    for E in reps:
        for a, b in combinations(E, 2):
            modulus = gcd(b-a, M)
            found = set()
            for y in range(2, M+1, 2):
                u, v = polar(a, y), polar(b, y)
                if u and v:
                    found.add((log[u]-log[v]) % modulus)
                if len(found) == modulus:
                    break
            assert found == set(range(modulus))
            print("pair", a, b, "excluded =", len(found), "last slope =", y)

    t = 3*pow(119, -1, M) % M
    assert (t*5117-129) % M == 0 and gcd(5117, M) == R
    template = [0]*R
    for i in range(1, M):
        template[i % R] |= 1 << ((log[1 ^ exp[i]] - t*i) % M)
    mask = (1 << M)-1
    unseen = [mask]*R
    samples = 0
    for y in range(2, M+1, 2):
        u, v, w = (polar(e, y) for e in reps[-1])
        if not (u and v and w):
            continue
        samples += 1
        shift = log[u]-log[w]        # log(p/s)
        delta = (log[u]-log[v]-t*shift) % M
        for j, row in enumerate(template):
            k = (j+shift) % R
            unseen[k] &= ~((row << delta) | (row >> (M-delta)))
        if not any(unseen):
            break
    rest = sum(row.bit_count() for row in unseen)
    print("trinomial classes =", R*M, "remaining =", rest, "slopes =", samples, "last slope =", y)
    assert rest == 0


def S(n):
    return sum(1 << (j*n//4) for j in range(4))


def T(n):
    return sum(1 << (j*n//3) for j in range(3))


def rotate():
    """Exact small controls. The proof for arbitrary sizes is separate."""
    from itertools import combinations_with_replacement
    count = 0
    for t in [3, 4]:
        for n in range(1, 41):
            for marks in combinations_with_replacement(range(n+1), t-1):
                ends = (0,) + marks + (n,)
                gaps = tuple(b-a for a, b in zip(ends, ends[1:]))
                assert any(all(t * sum((gaps+gaps)[i:i+j]) <= j*n for j in range(1,t))
                           for i in range(t))
                count += 1
    print("cyclic gap tests =", count)


def thresholds():
    cases = []
    for k in range(7, 61):
        m = (1 << k) - 1
        b, a = 1 << (3*k//4), 1 << (k//2)
        for h in range(1, m//b+1, 2):
            if m % h == 0:
                r = m//h
                assert r > b
                if r <= b+a-3:
                    cases.append((k, r))
                edges = {(2**i+2**j) % r for i,j in combinations(range(k), 2)}
                assert len(edges) == k*(k-1)//2
                for i, j in combinations(range(k), 2):
                    e = (2**i + 2**j) % r
                    order = r//gcd(e, r)
                    if 2*(j-i) == k:
                        assert ((1 << (k//2))-1) % order == 0
                    else:
                        assert order > a-1, (k, r, i, j)
        for w in range(1, (k-1)//3+1):
            assert T(k)*((1 << w)-1) < 1 << (3*(k+w)//4)
    assert cases == [(9, 73)]
    assert pow(2,9,73) == 1 and pow(2,3,73) != 1
    assert [pow(1+(1<<j), 9, 73) for j in range(1,5)] == [46, 10, 72, 63]
    print("small gap exception =", cases[0], "distinct edge residues =", 9*8//2)
    equal = []
    for m in range(4, 513):
        assert S(m) > ((1 << (m//3))+1)**2
        if ((1 << m)+1) % S(m) == 0:
            equal.append((m,S(m)))
        if m >= 7 and m % 2:
            assert ((1 << m)+1)//3 >= S(m)
    assert equal == [(7, 43)]
    print("norm-one equality case =", equal[0])
    assert [(S(m), ((1 << (m//3))+1)**2) for m in range(4,12)] == [
        (15,9), (15,9), (27,25), (43,25), (85,25), (85,81), (165,81), (293,81)]
    assert 255 > 1 << (30//4) and 1023 % 255
    n = 12
    assert 4095 // gcd(4095, 12) == 1365 and 819 % 1365 and 4095 % 819 == 0
    print("dimension", n, "threshold =", 1 << (3*n//4),
          "example order =", ((1 << n)-1)//5, "Gold classes =",
          sum(gcd(i, n) == 1 for i in range(1, n))//2)


def signed_tests():
    # Rotate one of the two positive powers to zero. For three marks we
    # instead rotate the lone negative power to zero. Test the full gcd.
    count3 = count4 = 0
    for n in range(8, 49):
        z = [1 << i for i in range(n)]
        m = (1 << n)-1
        limit = 1 << (2*n//3 + 1)
        for i, j in combinations(range(1,n), 2):
            e = z[i] + z[j]
            assert gcd(m, e-1) < 1 << (n//2 + 1 + n%2)
            count3 += 1
            neg_length = min(j-i,n+i-j)
            for k in range(1,n):
                if k in (i,j) or min(k,n-k) == neg_length:
                    continue
                assert gcd(m, 1+z[k]-e) < limit
                count4 += 1
        for k in range(2*n//3+2, n+1):
            w = n-k
            assert w + k//2 + k%2 <= 2*n//3
            assert ((1 << (k//2))-1)*((1 << (k//6))+1) < limit
    print("signed triples =", count3, "unequal-length pairs =", count4)
    print("dimension 60, first bound =", 1 << 45, "sharper bound =", 1 << 41)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    thresholds()
    signed_tests()
    rotate()
    verify()
