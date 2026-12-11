"""Exact finite checks for the four-layer adjoint. Run with Python 3.10+."""
from collections import Counter
from math import gcd, lcm


def powers(n, p):
    m = (1 << n) - 1
    x, a, log = 1, [], [-1] * (m + 1)
    for j in range(m):
        assert x and log[x] == -1
        log[x] = j
        a.append(x)
        x *= 2
        if x > m:
            x ^= p
    assert x == 1
    return (lambda j: a[j % m]), log


def phase_checks():
    g, log = powers(4, 0x13)
    primitive = [j for j in range(15) if gcd(j, 15) == 1]
    coeff = {}
    for j in primitive:
        def trace(t):
            return g(t) ^ g(2*t) ^ g(4*t) ^ g(8*t)

        c = g(j) ^ g(-j)
        a, b = trace(j) ^ c, trace(-j) ^ c
        assert a and b and (log[b] - log[a]) % 15 == 2*j % 15
        assert a == g(2*j) ^ g(4*j) ^ g(8*j) ^ g(14*j)
        assert b == g(j) ^ g(7*j) ^ g(11*j) ^ g(13*j)
        coeff[j] = log[a], log[b]
    print("generator log pairs =", coeff[1], coeff[7])
    periods = {2: 12, 4: 10, 7: 12, 8: 12, 11: 30, 13: 12, 14: 30}
    for f in range(15):
        k = (f+1)*8 % 15
        for j in primitive:
            a, b = coeff[j]
            assert ((b-a)*k-j) % 15 == f*j % 15
            if f not in primitive:
                assert 15 // gcd(f*j, 15) in (1, 3, 5)
                continue
            if f == 1:
                assert ((8*b - 8*a)*k) % 15 == j
                continue
            t, x, y, n = j, 0, 0, 0
            while True:
                u, v = coeff[t]
                t, x, y = f*t % 15, (u-x) % 15, (v-y) % 15
                n += 1
                if t == j:
                    break
                assert n < 4
            assert n in (2, 4)
            order = lcm(15 // gcd(15, x), 15 // gcd(15, y))
            assert n*order == periods[f]
            if j == 1:
                print(f"f={f} phase return={n} log shifts=({x},{y}) period={n*order}")
    print("phase transitions checked = 120, possible exact periods = 1, 2, 10, 12, 30")
    for k in (1, 3):
        q = 2**k
        D = [(q**a-1)//(q-1) for a in range(4)]
        for s in (1, 3):
            i = s*k % 4
            good = [(a, b) for a in range(4) for b in range(4)
                    if (D[a]+2**s * D[b]) % 15 == 0]
            assert good == [(0, 0), (i, 4-i)]


def normal(columns):
    """Return the binary annihilator of the image, or 0 if rank is below 11."""
    rows = [0] * 12
    for x in columns:
        while x:
            j = x.bit_length()-1
            if not rows[j]:
                rows[j] = x
                break
            x ^= rows[j]
    assert 0 in rows
    if rows.count(0) != 1:
        return 0
    y = 1 << rows.index(0)
    for j, x in enumerate(rows):
        if (x & y).bit_count() % 2:
            y ^= 1 << j
    assert y and all((x & y).bit_count() % 2 == 0 for x in columns)
    return y


def walsh(values):
    step = 1
    while step < len(values):
        for offset in range(0, len(values), 2*step):
            for j in range(offset, offset+step):
                a, b = values[j], values[j+step]
                values[j], values[j+step] = a+b, a-b
        step *= 2
    return values


def twelve_bits():
    m = 4095
    g, log = powers(12, 0x1053)
    masks = [0]
    for i in range(12):
        mask = 0
        for j in range(12):
            tr = 0
            for a in range(12):
                tr ^= g((i+j) << a)
            assert tr in (0, 1)
            mask |= tr << j
        masks += [t ^ mask for t in masks]
    assert len(set(masks)) == 4096
    dual = [0]*4096
    for j, v in enumerate(masks):
        dual[v] = j
    def monomial(d, c):
        return [0] + [g(log[x]*d+c) for x in range(1, 4096)]
    def family(d, e, a, b):
        return [x ^ y for x, y in zip(monomial(d, a), monomial(e, b))]
    def normals(values):
        result = [0]
        for x in range(1, 4096):
            u = normal([values[x ^ (1 << j)] ^ values[x] ^ values[1 << j]
                        for j in range(12)])
            if not u:
                return None
            result.append(dual[u])
        return result
    for s in (1, 5, 7, 11):
        i = 3*s % 4
        d, e = 1 + 2**s, 2**(3*i) + 2**((s+3*(4-i)) % 12)
        assert gcd(e-d, m) == 105
        count = Counter()
        for j in range(15):
            r = 7*((13*j) % 15)
            z = j*273
            assert r*273 % m == z
            P = normals(family(d, e, 0, r))
            assert (P is not None) == (gcd(j, 15) == 1)
            if P is None:
                continue
            a = g(2*z) ^ g(4*z) ^ g(8*z) ^ g(14*z)
            b = g(z) ^ g(7*z) ^ g(11*z) ^ g(13*z)
            expected = family(d, e, log[a], log[b]-r)
            actual = [0]*4096
            for bit in range(12):
                w = walsh([1-2*((x >> bit) & 1) for x in P])
                for u, t in enumerate(masks):
                    diff = w[t] - w[0]
                    assert diff % 8 == 0
                    actual[u] |= ((diff // 8) % 2) << bit
            assert actual == expected and normals(actual) is None
            count[(log[b]-log[a]-r) % 15] += 1
        assert count == {5: 4, 10: 4}
        print(f"s={s}, exponents=({d},{e}), APN ratios = {39*sum(count.values())} of 585")
    print("12 bits, 60 classes, 32 APN, 131072 adjoint evaluations, 0 APN adjoints")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    phase_checks()
    twelve_bits()
