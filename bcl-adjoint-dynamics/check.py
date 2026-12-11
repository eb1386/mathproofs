"""Exact checks for exclude parity adjoints of the binary 3k-dimensional BCL family."""

from itertools import combinations
from math import gcd


class Field:
    """Polynomial-basis binary field with primitive element t (integer label 2)."""

    def __init__(self, modulus):
        self.n = modulus.bit_length() - 1
        self.size = 1 << self.n
        self.order = self.size - 1
        self.exp = []
        self.log = [-1] * self.size
        x = 1
        for j in range(self.order):
            assert x and self.log[x] == -1
            self.exp.append(x)
            self.log[x] = j
            x <<= 1
            if x >= self.size:
                x ^= modulus
        assert x == 1
        self.traces = [self.trace(x) for x in range(self.size)]

    def power(self, x, exponent):
        if not x:
            assert exponent > 0
            return 0
        return self.exp[self.log[x] * exponent % self.order]

    def mul(self, x, y):
        if not x or not y:
            return 0
        return self.exp[(self.log[x] + self.log[y]) % self.order]

    def trace(self, x):
        result = 0
        for _ in range(self.n):
            result ^= x
            x = self.mul(x, x)
        assert result in (0, 1)
        return result

    def dot(self, u, v):
        return self.traces[self.mul(u, v)]


def exponents(k, s):
    n = 3 * k
    i = s * k % 3
    assert i and gcd(s, n) == 1
    return 1 + (1 << s), (1 << (i*k)) + (1 << (((3-i)*k + s) % n))


def parameters(field, s, j):
    k = field.n // 3
    d, e = exponents(k, s)
    r = field.exp[((1 << k) - 1) * j]
    zeta = field.power(r, field.order // 7)
    assert zeta != 1 and field.power(zeta, 7) == 1
    A = field.power(1 ^ zeta, -1)
    B = field.mul(zeta, A)
    values = [field.power(x, d) ^ field.mul(r, field.power(x, e)) for x in range(field.size)]
    return values, A, field.mul(B, field.power(r, -1))


def plane_test():
    # Four normalized EKP representatives include two lying outside the norm-one subgroup.
    field = Field(0x1053)
    inverse_pairing = {}
    for y in range(field.size):
        dual = sum(field.dot(1 << i, y) << i for i in range(field.n))
        inverse_pairing[dual] = y
    assert len(inverse_pairing) == field.size
    expected = {7: (3276, 2996), 15: (2340, 2910), 45: (3510, 1125), 49: (3549, 1589)}
    for index, logs in expected.items():
        r = field.exp[index]
        values = [field.power(x, 3) ^ field.mul(r, field.power(x, 528)) for x in range(field.size)]
        anchors = []
        for u in (1, 2):
            points = [x for x in range(1, field.size) if field.dot(u, x) == 0]
            assert len(points) == 2047
            counts = [0] * field.size
            for x, y in combinations(points, 2):
                z = x ^ y
                if y < z:
                    counts[values[x] ^ values[y] ^ values[z]] += 1
            assert counts[0] == 0 and sum(counts) == 698027
            mask = sum(((counts[1 << i] + 1) % 2) << i for i in range(field.n))
            value = inverse_pairing[mask]
            assert all(field.dot(v, value) == (counts[v]+1) % 2 for v in range(1, field.size))
            anchors.append(value)
        delta = field.power(2, 3) ^ field.power(2, 528)
        b = field.mul(anchors[1] ^ field.mul(anchors[0], field.power(2, 3)), field.power(delta, -1))
        a = anchors[0] ^ b
        assert (field.log[a], field.log[b]) == logs
        if index % 15 == 0:
            assert parameters(field, 1, index // 15) == (values, a, b)
        print(f"12 bits, ratio exponent = {index}, planes per hyperplane = {sum(counts)}, "
              f"adjoint coefficient logs = {logs}")


def unique_normal(columns, n):
    rows = {}
    for word in columns:
        while word:
            i = word.bit_length() - 1
            if i not in rows:
                rows[i] = word
                break
            word ^= rows[i]
    assert len(rows) == n - 1
    free, = set(range(n)) - rows.keys()
    mask = 1 << free
    for i in sorted(rows):
        if (mask & rows[i]).bit_count() % 2:
            mask |= 1 << i
    assert mask and all((mask & x).bit_count() % 2 == 0 for x in columns)
    return mask


def normal_test(field, s, j):
    values, a, b = parameters(field, s, j)
    d, e = exponents(field.n // 3, s)
    basis = [1 << i for i in range(field.n)]
    # Each returned normal is an ordinary binary dot-product mask for pi.
    normals = [0]
    for x in range(1, field.size):
        columns = [values[x] ^ values[y] ^ values[x ^ y] for y in basis]
        normals.append(unique_normal(columns, field.n))
    # A quadratic map at zero, the basis vectors and their pairwise sums determines all values.
    probes = [0] + basis + [x ^ y for x, y in combinations(basis, 2)]
    # Integer lanes of n+1 bits cannot carry across coordinates.
    width = field.n + 1
    lane_mask = sum(1 << (width*i) for i in range(field.n))
    packed = [sum(((v >> i) & 1) << (width*i) for i in range(field.n)) for v in normals]
    for u in probes:
        predicted = field.mul(a, field.power(u, d)) ^ field.mul(b, field.power(u, e))
        total = sum(v for x, v in enumerate(packed) if field.dot(x, u))
        assert total & lane_mask == 0
        expected = sum(field.dot(v, predicted) << (width*i) for i, v in enumerate(basis))
        assert (total >> 1) & lane_mask == expected
    ratio_exponent = ((1 << (field.n//3)) - 1) * j
    print(f"{field.n} bits, s = {s}, ratio exponent = {ratio_exponent}, "
          f"APN directions = {len(normals)-1}, interpolation points = {len(probes)}")


def cycle_test():
    field = Field(0b1011)
    for k in range(7):
        for j in range(1, 7):
            phase, p, q = j, 0, 0
            for turn in range(1, 15):
                log_a = -field.log[1 ^ field.exp[phase]]
                p, q = (log_a - p) % 7, (log_a + phase - q) % 7
                phase = phase * (k - 1) % 7
                if not phase:
                    assert k == 1 and turn == 1
                    break
                if k == 0 and turn == 2:
                    assert (p, q) == (j, -j % 7)
                if turn % 2 == 0 and (phase, p, q) == (j, 0, 0):
                    assert turn == [14, None, 2, 6, 6, 6, 6][k]
                    break
            else:
                raise AssertionError((k, j))
    print("phase transitions checked = 42, possible exact periods = 1, 2, 3, 6, 14")


def period_fourteen_example():
    """Evaluate the formula on the 21-bit example without a logarithm table."""
    order = (1 << 21) - 1

    def mul(x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            y >>= 1
            x <<= 1
            if x > order:
                x ^= 0x200005
        return value

    def power(x, m):
        result = 1
        while m:
            if m & 1:
                result = mul(result, x)
            x = mul(x, x)
            m >>= 1
        return result

    assert order == 7**2 * 127 * 337 and power(2, order) == 1
    assert all(power(2, order // p) != 1 for p in (7, 127, 337))
    assert exponents(7, 1) == (3, 32896)
    a, b = 1, power(2, 127)
    start = a, b
    seen = set()
    for _ in range(14):
        assert (a, b) not in seen
        seen.add((a, b))
        ratio = mul(b, power(a, order - 1))
        z = power(ratio, order // 7)
        assert z != 1 and power(ratio, order // 127) == 1
        a, b = power(mul(a, 1 ^ z), order - 1), mul(z, power(mul(b, 1 ^ z), order - 1))
    assert (a, b) == start
    print(f"21 bits, exponents = {exponents(7, 1)}, first return = {len(seen)}")


if __name__ == "__main__":
    cycle_test()
    period_fourteen_example()
    plane_test()
    for modulus, s, j in [(0x1053, 5, 1), (0x8003, 1, 1), (0x8003, 2, 3)]:
        normal_test(Field(modulus), s, j)
