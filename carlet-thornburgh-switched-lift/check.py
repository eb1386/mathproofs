"""Exact verification of the switched-cube adjoint formula and its root factors."""
from collections import Counter
from itertools import combinations


def walsh(signs):
    out = list(signs)
    width = 1
    while width < len(out):
        for start in range(0, len(out), 2 * width):
            for i in range(start, start + width):
                a, b = out[i], out[i + width]
                out[i], out[i + width] = a + b, a - b
        width *= 2
    return out


class Field:
    def __init__(self, n, modulus):
        self.n = n
        self.size = 1 << n
        self.exp = []
        x = 1
        for _ in range(self.size - 1):
            self.exp.append(x)
            x <<= 1
            if x & self.size:
                x ^= modulus
        assert x == 1 and set(self.exp) == set(range(1, self.size))
        self.log = {alpha: j for j, alpha in enumerate(self.exp)}
        self.tr = []
        for x in range(self.size):
            t = 0
            for j in range(n):
                t ^= self.power(x, 1 << j)
            assert t in (0, 1)
            self.tr.append(t)
        self.dual = [
            sum(self.tr[self.mul(b, 1 << j)] << j for j in range(n))
            for b in range(self.size)
        ]
        assert len(set(self.dual)) == self.size

    def mul(self, x, y):
        if not x or not y:
            return 0
        return self.exp[(self.log[x] + self.log[y]) % (self.size - 1)]

    def power(self, x, exponent):
        if not x:
            return 0
        return self.exp[self.log[x] * exponent % (self.size - 1)]


def derivative_normals(F, n):
    """Binary dot-product labels of the hyperplanes, directly from the polar images."""
    P = [0]
    for a in range(1, len(F)):
        pivots = {}
        for i in range(n):
            x = F[0] ^ F[a] ^ F[1 << i] ^ F[a ^ (1 << i)]
            while x and x.bit_length() - 1 in pivots:
                x ^= pivots[x.bit_length() - 1]
            if x:
                pivots[x.bit_length() - 1] = x
        assert len(pivots) == n - 1
        b, = (1 << i for i in range(n) if i not in pivots)
        for i, row in sorted(pivots.items()):
            b ^= ((row & b).bit_count() % 2) << i
        assert b and all((b & row).bit_count() % 2 == 0 for row in pivots.values())
        P.append(b)
    return P


def formula(K, d, u):
    w = K.mul(d, K.power(u, 3))
    value = w ^ K.power(w, 3) ^ K.power(w, 6)
    value ^= K.power(w, 3 * (K.size // 8)) ^ K.power(w, 3 * (K.size // 4))
    return K.mul(K.power(d, -1), value)


def seed(F, K):
    u = 290
    assert K.dual[u] == 4
    for a in range(1, K.size):
        fibers = Counter(F[x] ^ F[x ^ a] for x in range(K.size))
        assert len(fibers) == 512 and set(fibers.values()) == {2}
    H = [x for x in range(K.size) if K.tr[K.mul(u, x)] == 0]
    counts = [0] * K.size
    for x, y in combinations(H[1:], 2):
        if y < (x ^ y):
            counts[F[0] ^ F[x] ^ F[y] ^ F[x ^ y]] += 1
    assert counts[0] == 0 and all(value % 2 for value in counts[1:])
    assert (len(H), sum(counts), min(counts[1:]), max(counts[1:])) == (512,43435,29,57)
    print("ten-bit witness: d = 516, trace normal = 290, binary mask = 4, hyperplane points = 512")
    print("planes = 43435, labels of odd multiplicity = 1023, minimum = 29, maximum = 57")


def small_odd(K, F, adjoint_dual):
    """Independently evaluate the defining plane counts at every nonzero normal."""
    total = 0
    for mask in range(1, K.size):
        H = [x for x in range(1,K.size) if (x & mask).bit_count() % 2 == 0]
        parity = 0
        for x, y in combinations(H, 2):
            z = x ^ y
            if y < z:
                v = F[0] ^ F[x] ^ F[y] ^ F[z]
                assert v
                parity ^= 1 << v
                total += 1
        for v in range(1, K.size):
            expected_bit = 1 ^ ((parity >> v) & 1)
            assert (v & adjoint_dual[mask]).bit_count() % 2 == expected_bit
    assert total == (K.size-1) * (K.size//2-1) * (K.size//2-2) // 6
    print(f"dimension = {K.n}, all-mask plane-count cross-check, incidences = {total}")


def check_parameter(K, d):
    n = K.n
    c = K.power(d, -3)
    F = [K.power(x, 3) ^ d * K.tr[K.mul(c, K.power(x, 9))] for x in range(K.size)]
    P = derivative_normals(F, n)
    # Tr(v*P_field(x)) is the binary dot product between field label v and
    # the mask P(x), because P(x) is the trace-dual mask of P_field(x).
    adjoint_dual = [0] * K.size
    for j in range(n):
        W = walsh([1 - 2*((b >> j) & 1) for b in P])
        for mask in range(K.size):
            delta = W[mask] - W[0]
            assert delta % 8 == 0
            adjoint_dual[mask] |= ((delta // 8) % 2) << j
    if n >= 6:
        for u in range(K.size):
            assert adjoint_dual[K.dual[u]] == K.dual[formula(K,d,u)]
    if n in (5,7,9) and d == 1:
        small_odd(K,F,adjoint_dual)
    if n == 5 and d == 1:
        for u in range(K.size):
            corrected = formula(K,1,u) ^ K.power(u,2) ^ K.power(u,4)
            assert adjoint_dual[K.dual[u]] == K.dual[corrected]
    count = adjoint_dual[1:].count(0)
    if n % 2:
        expected = 35 if n % 35 == 0 else 0
    elif K.log[d] % 3:
        expected = 15 if n % 10 == 0 and n % 30 else 0
    else:
        expected = 30*(n % 30 == 0) + 105*(n % 70 == 0)
    assert count == expected
    if n == 10 and d == 516:
        seed(F,K)
    return count


def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f


def gcd(f, g):
    while g:
        f, g = g, remainder(f, g)
    return f


def multiply(f, g):
    out = 0
    while g:
        if g & 1:
            out ^= f
        f <<= 1
        g >>= 1
    return out


def powmod(f, exponent, modulus):
    out = 1
    while exponent:
        if exponent & 1:
            out = remainder(multiply(out, f), modulus)
        f = remainder(multiply(f, f), modulus)
        exponent >>= 1
    return out


def primes(n):
    out = []
    trial = 2
    while trial * trial <= n:
        if n % trial == 0:
            out.append(trial)
            while n % trial == 0:
                n //= trial
        trial += 1
    if n > 1:
        out.append(n)
    return out


def factors():
    def poly(support):
        return sum(1 << j for j in support)

    f10 = poly([0,7,10])
    f35 = poly([0,3,5,7,12,13,14,15,17,19,20,23,25,26,29,32,35])
    assert multiply(f10,f35) == poly([0,3,5,21,45])
    for f in (f10,f35):
        d = f.bit_length()-1
        assert powmod(2, 1 << d, f) == 2
        for p in primes(d):
            assert gcd(f, powmod(2, 1 << (d // p), f) ^ 2) == 1
        order = (1 << d)-1
        assert powmod(2, order, f) == 1
        for p in primes(order):
            assert powmod(2, order // p, f) != 1
        print(f"irreducible factor degree = {d}, root order = {order}")


def main():
    factors()
    fields = [(4,0x13),(5,0x25),(6,0x43),(7,0x83),(8,0x11D),(9,0x211),
              (10,0x409),(11,0x805),(12,0x1053),(13,0x201B),(14,0x402B)]
    for n, modulus in fields:
        K = Field(n,modulus)
        ds = list(range(1, K.size)) if n == 4 else [1,2,4]
        if n == 10:
            ds.append(516)
        counts = [check_parameter(K,d) for d in ds]
        print(f"dimension = {n}, parameters = {ds}, nonzero adjoint roots = {counts}")


if __name__ == "__main__":
    main()
