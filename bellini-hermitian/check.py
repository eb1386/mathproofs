"""Exact tests of the binary polar equations for recovering the F4 structure."""

from hashlib import sha256
from itertools import combinations, permutations, product


def apply(columns, x):
    value = 0
    while x:
        bit = x & -x
        value ^= columns[bit.bit_length() - 1]
        x ^= bit
    return value


def table_from_polar(linear, upper):
    """Reconstruct a quadratic truth table with F(0)=0 from its coefficients."""
    n = len(linear)
    pairs = list(zip(combinations(range(n), 2), upper, strict=True))
    result = []
    for x in range(1 << n):
        y = apply(linear, x)
        for (i, j), coefficient in pairs:
            if (x >> i) & (x >> j) & 1:
                y ^= coefficient
        result.append(y)
    return result


class Polar:
    def __init__(self, table):
        self.table = table
        self.n = n = (len(table) - 1).bit_length()
        assert len(table) == 1 << n and all(0 <= y < len(table) for y in table)
        self.basis = tuple(1 << i for i in range(n))
        self.pairs = list(combinations(range(n), 2))
        upper = [self.at(self.basis[i], self.basis[j]) for i, j in self.pairs]
        linear = [table[x] ^ table[0] for x in self.basis]
        assert table_from_polar(linear, upper) == [y ^ table[0] for y in table]
        # Quadraticity is now established, so the kernel test proves APN.
        for x in range(1, len(table)):
            assert {y for y in range(len(table)) if self.at(x, y) == 0} == {0, x}

    def at(self, x, y):
        f = self.table
        return f[x ^ y] ^ f[x] ^ f[y] ^ f[0]

    def image(self, action):
        """Entries B(S e_i,e_j)+B(e_i,S e_j) in the order of the rows."""
        return [self.at(action[i], self.basis[j]) ^ self.at(self.basis[i], action[j])
                for i, j in self.pairs]

    def preserves(self, action):
        return all(self.at(action[i], action[j]) == self.at(self.basis[i], self.basis[j])
                   for i, j in self.pairs)

    def recover(self):
        n = self.n
        width = n * n
        rhs_bit = 1 << width
        rows = [0] * (n * len(self.pairs))
        # Build columns by evaluating the linear map on matrix units. Each
        # unknown occupies one bit in a column-major encoding of the action.
        for i in range(n):
            for j in range(n):
                unit = [0] * n
                unit[i] = self.basis[j]
                for k, value in enumerate(self.image(unit)):
                    for bit in range(n):
                        if (value >> bit) & 1:
                            rows[n * k + bit] |= 1 << (n * i + j)
        target = [self.at(self.basis[i], self.basis[j]) for i, j in self.pairs]
        for k, value in enumerate(target):
            for bit in range(n):
                if (value >> bit) & 1:
                    rows[n * k + bit] |= rhs_bit

        pivots = {}
        inconsistent = False
        for row in rows:
            while row & (rhs_bit - 1):
                p = (row & (rhs_bit - 1)).bit_length() - 1
                if p not in pivots:
                    pivots[p] = row
                    break
                row ^= pivots[p]
            else:
                inconsistent |= bool(row & rhs_bit)
        rank = len(pivots)
        free = set(range(width)) - pivots.keys()
        assert len(free) == 1
        free_bit = 1 << free.pop()

        def solutions(homogeneous):
            if inconsistent and not homogeneous:
                return set()
            result = set()
            for packed in (0, free_bit):
                for p, row in sorted(pivots.items()):
                    rhs = not homogeneous and bool(row & rhs_bit)
                    if ((row & packed).bit_count() & 1) != rhs:
                        packed |= 1 << p
                action = tuple((packed >> (i * n)) & ((1 << n) - 1) for i in range(n))
                expected = [0] * len(target) if homogeneous else target
                assert self.image(action) == expected
                result.add(action)
            return result

        assert solutions(True) == {(0,) * n, self.basis}
        found = solutions(False)
        for action in found:
            assert self.preserves(action)
            inverse = tuple(x ^ y for x, y in zip(action, self.basis))
            assert inverse in found and inverse != action
            for x in range(1 << n):
                y = apply(action, x)
                assert apply(action, y) == x ^ y
                assert apply(inverse, y) == x
        return rank, rank + int(inconsistent), found


def field(n):
    """Find a primitive modulus. A full cycle certifies all nonzero residues are units."""
    order = (1 << n) - 1
    for modulus in range((1 << n) + 1, 2 << n, 2):
        exp = []
        x = 1
        for _ in range(order):
            exp.append(x)
            x <<= 1
            if x > order:
                x ^= modulus
            if x == 1:
                break
        if len(exp) == order and x == 1:
            assert set(exp) == set(range(1, order + 1))
            break
    else:
        raise ValueError("no primitive field modulus")
    log = {x: j for j, x in enumerate(exp)}

    def multiply(x, y):
        return exp[(log[x] + log[y]) % order] if x and y else 0

    def power(x, e):
        assert e > 0
        return exp[log[x] * e % order] if x else 0

    return multiply, power, exp


def enumerate_actions(p, solutions):
    """Check all invertible inputs directly, without the recovery equations."""
    invertible = 0
    symmetries = set()
    for action in permutations(range(1, 1 << p.n), p.n):
        if len({apply(action, x) for x in range(1 << p.n)}) != 1 << p.n:
            continue
        invertible += 1
        if p.preserves(action):
            symmetries.add(action)
    assert symmetries == solutions | {p.basis}
    print(f"direct GL({p.n},2) matrices={invertible} input-only symmetries={len(symmetries)}")
    return invertible


def check_all_three_bit_equations(p, solutions):
    """Compare direct evaluations at all x,y with the matrix-unit calculation."""
    homogeneous, inhomogeneous = set(), set()
    target = [p.at(x, y) for x in range(8) for y in range(8)]
    for action in product(range(8), repeat=3):
        image = [apply(action, x) for x in range(8)]
        values = [p.at(image[x], y) ^ p.at(x, image[y]) for x in range(8) for y in range(8)]
        if not any(values):
            homogeneous.add(action)
        if values == target:
            inhomogeneous.add(action)
    assert homogeneous == {(0, 0, 0), p.basis} and inhomogeneous == solutions
    print(f"direct 3-bit endomorphisms=512 homogeneous={len(homogeneous)} "
          f"inhomogeneous={len(inhomogeneous)}")


def test_gold(n, exponent):
    mul, power, exp = field(n)
    f = [power(x, exponent) for x in range(1 << n)]
    p = Polar(f)
    rank, augmented, solutions = p.recover()
    expected = set()
    if n % 2 == 0:
        omega = exp[len(exp) // 3]
        assert mul(omega, omega) == omega ^ 1
        expected = {tuple(mul(z, e) for e in p.basis) for z in (omega, omega ^ 1)}
        # Frobenius conjugates the two independently specified scalar actions.
        frobenius = [mul(x, x) for x in range(1 << n)]
        assert len(set(frobenius)) == 1 << n
        for scalar in (0, 1, omega, omega ^ 1):
            assert all(frobenius[mul(scalar, x)] == mul(frobenius[scalar], frobenius[x])
                       for x in range(1 << n))
        for i, j in p.pairs:
            x, y = p.basis[i], p.basis[j]
            assert p.at(frobenius[x], frobenius[y]) == frobenius[p.at(x, y)]
        assert len({frozenset((x, mul(omega, x), mul(omega ^ 1, x)))
                    for x in range(1, 1 << n)}) == len(exp) // 3
    assert solutions == expected
    print(f"gold n={n} exponent={exponent} rank={rank} augmented={augmented} generators={len(solutions)}")
    if n in (3, 4):
        assert enumerate_actions(p, solutions) == {3: 168, 4: 20160}[n]
    if n == 3:
        check_all_three_bit_equations(p, solutions)

    if n == 10:
        # Two explicitly different transvections, an input translation and an
        # affine output term. The input transvection is its own inverse.
        def input_change(x):
            return x ^ ((x & 1) << 9)

        def output_change(x):
            return x ^ (((x >> 8) & 1) << 1)

        changed = Polar([output_change(f[input_change(x) ^ 23]) ^ x ^ 61 for x in range(1 << n)])
        rank2, augmented2, actual = changed.recover()
        transported = {tuple(input_change(apply(s, input_change(e))) for e in p.basis)
                       for s in expected}
        assert actual == transported and actual.isdisjoint(expected)
        assert (rank2, augmented2) == (rank, augmented)
        for i, j in p.pairs:
            x, y = p.basis[i], p.basis[j]
            assert changed.at(x, y) == output_change(p.at(input_change(x), input_change(y)))
        print(f"changed coordinates n=10 exponent={exponent} transported_generators={len(actual)}")


def test_bl5():
    # Row five of Beierle and Leander's apn_10bit.txt, doi:10.5281/zenodo.4738942.
    # The 45 coefficients are polarization on lexicographic binary basis pairs.
    upper = [145, 568, 128, 714, 719, 982, 723, 16, 142, 290, 911, 256, 619,
             609, 83, 601, 32, 580, 225, 512, 809, 829, 166, 845, 887, 450,
             1023, 429, 389, 332, 273, 900, 1, 858, 778, 546, 247, 2, 331,
             955, 494, 4, 137, 988, 274]
    linear = [744, 559, 929, 189, 378, 756, 535, 977, 93, 186]
    table = table_from_polar(linear, upper)
    digest = sha256(b"".join(x.to_bytes(2, "little") for x in table)).hexdigest()
    assert digest == "3c84ccbb320bcf6c8e6821cf2ee47f7673e7392d5539d9b17409f58e3450f072"
    rank, augmented, solutions = Polar(table).recover()
    assert (rank, augmented, solutions) == (99, 100, set())
    print(f"beierle-leander #5 n=10 rank={rank} augmented={augmented} generators=0")


def hermitian_orbit():
    """Compare the full EA polar test with semilinearity on the Hermitian plane."""
    # Binary 2 represents w and 3 represents w^2=w+1.
    w = [0, 2, 3, 1]
    bar = [0, 1, 3, 2]

    def mul(a, b):
        return (b if a & 1 else 0) ^ (w[b] if a & 2 else 0)

    def evaluate(x):
        a, b = x & 3, x >> 2
        # Diagonal norms and the two bits of the off-diagonal entry
        # give all four binary coordinates of the Hermitian matrix xx*.
        return mul(a, bar[a]) | (mul(b, bar[b]) << 1) | (mul(a, bar[b]) << 2)

    f = [evaluate(x) for x in range(16)]
    p = Polar(f)
    scalar = [w[x & 3] | (w[x >> 2] << 2) for x in range(16)]
    assert all(f[scalar[x]] == f[x] for x in range(16))
    assert len(set(f)) == 6

    def outputs(columns):
        return [p.at(columns[i], columns[j]) for i, j in p.pairs]

    values = outputs(p.basis)
    # For each output vector, fix one expression as a sum of polar values.
    def combine(rows, mask):
        result = 0
        for i, row in enumerate(rows):
            if (mask >> i) & 1:
                result ^= row
        return result

    expressions = {combine(values, m): m for m in range(1 << len(values))}
    assert len(expressions) == 16
    linear = twisted = invertible = 0
    for columns in permutations(range(1, 16), 4):
        a = [apply(columns, x) for x in range(16)]
        if len(set(a)) != 16:
            continue
        invertible += 1
        # This recovers the only possible binary output map, independently
        # of the distinguished scalar. Check every basis pair for consistency.
        images = outputs(columns)
        c = tuple(combine(images, expressions[b]) for b in p.basis)
        ea = all(apply(c, y) == z for y, z in zip(values, images))
        plain = all(a[scalar[x]] == scalar[a[x]] for x in p.basis)
        twist = all(a[scalar[x]] == scalar[scalar[a[x]]] for x in p.basis)
        assert not (plain and twist)
        assert ea == (plain or twist)
        if ea:
            assert len({apply(c, y) for y in range(16)}) == 16
            assert all(f[a[x]] == apply(c, f[x]) for x in range(16))
            linear += plain
            twisted += twist
    assert (invertible, linear, twisted) == (20160, 180, 180)
    print(f"hermitian plane inputs = {invertible}, compatible = {linear+twisted}, "
          f"linear = {linear}, conjugate-linear = {twisted}, mismatches = 0")



# Binary polar tensors calculated from Bellini, arXiv 2611.18358, Table VIII.
# The row order is that of data/quadratic_classes.tsv in his paper artifact
# at revision 6f8a932a9f935e5fa8ea39208046e486a3436743.
# From the least significant end, the successive 10-bit fields are
# F(e_i + e_j) + F(e_i) + F(e_j) + F(0) for lexicographic pairs i < j.
POLARS = (
    0x0568eb0c26d459942c642adb258d80432b40d868ab4305041681b025369489989109602362032052092900a00c312d0010190294404805006,  # row 1
    0x2ddafeeeebd0d0f6818ac4a4a24f643614d8d15abe889053820326c57654c09058909024c3ce8984802920202016697750404054981191102,  # row 2
    0x0578ef0d269459942d642adb258d80032b40d968ab5305041681b021369489989108602362072152092900a00c712d0010190294404805006,  # row 3
    0x0bbb5fe11d945994c1642adb258dbb032b403568a59305041681b3913694899891e4602361b7cd52092900a037712d0010190294404805006,  # row 4
    0x07013eb996dc030d52798d84c1d012369644945c7e05a642885592a95407bab101fc376e35dfec40612fe4c4d98ec68bc5cb980e08d9a5776,  # row 5
    0x3b5d97481f0481bda839c5ca09a0317d2a4241f7f6f28e3451113e9105e15df945bab7b479254e543b4075ace1a5b56fd78887b12b5e59139,  # row 6
    0x1d268cd002353982562a5f4418afeda1ccea25715e308b82f7e6b1b17767b2b7dc6564eb2f7afec6fea99b79445e34d83f27da6e23cc051ef,  # row 7
    0x3c8b7dc280884b70d7a080c3b48fea61541a7d02fc18861011d55829a08f5fc61e3f63d9611f60f31a4e1fff45c98fa5687a20f70e6e1fe1e,  # row 8
    0x10718812adeeb4f11cbd6092a0422f451de42427effacfc29e383501cce4f5418bf9a85295ebe6ebe51b97d5c26ff4cba2ed1d15f06a642f6,  # row 9
    0x1259fb38ec05c76da5340a64673a3e00384a1ecceb039509ae4bc5287542ce2074997a95be0b421d27dd7c0a031bced897b3120830fdf3364,  # row 10
    0x2fbaed6481bfdbe6640bb150dd2bb2f4cf2de92eb391fcfae4865f164fee5e16e4a208752f20285379bb19d05d10f6bd982f3251452d60bf8,  # row 11
    0x02f74414489833e9fb6984bf6ab30daa9d8cff82f5434ff4ede2e95f4494609ef77b7cd742d75fc78742e72469003a6721a4167889242f7a0,  # row 12
    0x294765f06ded44cbe6873f68390ea693cedbbd677412a6a7e8fd3e74c7d17df2c8217610f365b5bf6d5baae67e329557d5960518eb038cb62,  # row 13
    0x0c0921ff5fa99dbf5e28edaffe1687f87e6f6e910d21703e064dd370b4a3a9129850c659c264c32579bb5172dae7f9628007f5a8317914666,  # row 14
    0x1bd06ae1ccf790366de5933f6d560bfb990c0df4874a119d6ca5227431f3c26c06826d2df623abddf7488bef512074283204403ca5685266b,  # row 15
    0x3c347efc07ba2d8533664b671a4c1c8d0e6b60caee45a55fc54dc6cad6fbbaae923cd30f2a8394682aeeee70cc62b404e207f5a0ef4e01752,  # row 16
    0x196fb7d146eaa93fe634727eefe3e6c168b41fd55be16ed52f9eabb4955b27a6907c8d66f43ae570249feb327f609d37f219d265541c90a32,  # row 17
    0x10055880b58ab103035af2808167bf3c865010b7bce5f9e43280875d6f79cbf3c86501174e5bcae3b221e74f00a222e9cb795c764741b6801,  # row 18
    0x3178fe50436c44a1bcd7562251774e0e4fc49157b602707288f8ac34af6c04e0e4fe714b49778c360272307fce49716af57186cd6c46f9247,  # row 19
    0x112f7089011eeeed4b008f788b0ad6801e1111531856b7ff70b77d34a6cf729800e191020964539866b4038f4888e042d3f5acfb28808e091,  # row 20
    0x1721cf9423570d23a2a12c67c42a32e630798fe5a8eeadc8374391001bd38370250efb6bc086e844815028877ae4c557f1d4918d7f648cb4e,  # row 21
    0x310816605cc9ed507098cb74b74c8742434a48fe4c626db4a56d7078fa1a4dfb6bea3de4ece26df8dc7fa3909976409cc35b9605f12641c6c,  # row 22
    0x18d2895da52128f175185790fbdc8655268a92056ff8388ce595cb9013801e45e3e9cc7ea0e9585848155f771c642463ac1492d0ce7a11711,  # row 23
    0x30e23a5bcb8bb5548b54905197c2b28e21d14524e927873dc8a98065d021447fccb8622b72de6e3f4206dceb76d15540c8856260d43009c0b,  # row 24
    0x1da5f6d7e83820655a1373c557acde5a55d89df566071a64984a5b53d571e0bfc8513cbb316ec3eba00766f0923359a3e09820c8c92e93f21,  # row 25
    0x100198700ccc0e8cee18361d78770c374cffd72c4ef03d064823a2bc78bf80840d10010583127da1c0443809008d418980b264c0080502c01,  # row 26
    0x100058c33cc6e56c8e0dd3c768473b1ce799952e47703d068833a2accc3f80840e100105a19b7d21c0443809008d50ce80f244c0080502c01,  # row 27
    0x1000e87f394c8ab47d1936e964c90cb76cdedb300682003868aad18034eb040391510103038adbd58201c809008e01c598a6bd30400502c01,  # row 28
    0x300370aa2585526cb33777c2e8ae2673ef18a52fce7200387661c2a07cf24403919b0105431a83dac201c809008d218da593b3a0400502c01,  # row 29
)


def check_classes():
    success = []
    failure = []
    assert len(POLARS) == len(set(POLARS)) == 29
    for number, packed in enumerate(POLARS, 1):
        assert 0 < packed < (1 << 450)
        upper = [(packed >> (10*i)) & 1023 for i in range(45)]
        p = Polar(table_from_polar([0]*10, upper))
        rank, augmented, generators = p.recover()
        assert rank == 99
        if generators:
            assert augmented == 99 and len(generators) == 2
            success.append(number)
        else:
            assert augmented == 100
            failure.append(number)
    print(f"bellini polar tables = {len(POLARS)}, ranks 99/99 = {len(success)}, "
          f"ranks 99/100 = {len(failure)}")
    print(f"rows with no generator = {failure}")
    assert failure == [7, 8, 9, 10, 11, 12, 18, 19, 20, 26, 27, 28, 29]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for dim in range(3, 11):
        test_gold(dim, 3)
    test_gold(10, 9)
    test_bl5()

    hermitian_orbit()
    check_classes()
