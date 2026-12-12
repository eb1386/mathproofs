"""Exact certificate for the full-distance example over F_3. Run with Python 3."""

from itertools import combinations


P = 3
H = 6
SIZE = P**H
ORDER = SIZE - 1
BASIS = [P**i for i in range(H)]
DIGITS = [tuple((x // b) % P for b in BASIS) for x in range(SIZE)]


def encode(digits):
    return sum(x * b for x, b in zip(digits, BASIS))


def times_x(z):
    # Polynomial basis with x^6 = -x^5 - 2.
    d = DIGITS[z]
    return encode((d[5], d[0], d[1], d[2], d[3], (d[4] - d[5]) % P))


EXP = [1]
for _ in range(ORDER - 1):
    EXP.append(times_x(EXP[-1]))
assert len(set(EXP)) == ORDER and 0 not in EXP and times_x(EXP[-1]) == 1
LOG = {x: i for i, x in enumerate(EXP)}
# Addition in the polynomial basis is independent of the logarithm table.
ADD = [tuple(encode((a + b) % P for a, b in zip(dx, dy)) for dy in DIGITS)
       for dx in DIGITS]
NEG = [encode((-a) % P for a in dx) for dx in DIGITS]


def mul(a, b):
    return EXP[(LOG[a] + LOG[b]) % ORDER] if a and b else 0


def power(a, e):
    return EXP[(LOG[a] * e) % ORDER] if a else int(e == 0)


FROB = [[power(a, P**i) for a in range(SIZE)] for i in range(H)]


def trace(a):
    z = 0
    for row in FROB:
        z = ADD[z][row[a]]
    assert z < P
    return z


TAU = EXP[ORDER // 8]
TAU2 = mul(TAU, TAU)
assert power(TAU, 8) == 1 and power(TAU, 4) == 2
TRACE = [trace(a) for a in range(SIZE)]


def wedge(i, j, y, z):
    one = mul(FROB[i][y], FROB[j][z])
    two = mul(FROB[j][y], FROB[i][z])
    return ADD[one][NEG[two]]


def twist(y, z, odd_coeff):
    odd = ADD[wedge(1, 3, y, z)][wedge(1, 5, y, z)]
    return ADD[mul(odd_coeff, odd)][wedge(2, 4, y, z)]


def beta(v, w, odd_coeff):
    x, y = v
    u, z = w
    det = ADD[mul(x, z)][NEG[mul(u, y)]]
    return ADD[det][twist(y, z, odd_coeff)]


def echelon(rows):
    basis = {}
    for row in rows:
        v = reduce_row(row, basis)
        pivot = next((i for i, x in enumerate(v) if x), None)
        if pivot is not None:
            inv = v[pivot]  # Both nonzero elements of F_3 are self-inverse.
            basis[pivot] = [(x * inv) % P for x in v]
    return basis


def reduce_row(row, basis):
    v = list(row)
    for i in sorted(basis):
        if v[i]:
            multiplier = v[i]
            v = [(x - multiplier * y) % P for x, y in zip(v, basis[i])]
    return v


def matrix_checks():
    basis = [(x, 0) for x in BASIS] + [(0, y) for y in BASIS]
    matrices = [[[beta(v, w, coeff) for w in basis] for v in basis]
                for coeff in (1, TAU2)]
    right_columns = []
    for x, y in basis:
        right_columns.append(DIGITS[mul(x, TAU)] + DIGITS[mul(y, TAU)])
    families = [set(), set()]
    rank_counts = [{}, {}]
    for b in range(SIZE):
        grams = []
        for i, matrix in enumerate(matrices):
            parameter = b if i == 0 else mul(b, TAU)
            gram = [[TRACE[mul(parameter, z)] for z in row] for row in matrix]
            assert all(gram[j][j] == 0 for j in range(2 * H))
            assert all((gram[j][k] + gram[k][j]) % P == 0
                       for j, k in combinations(range(2 * H), 2))
            rank = len(echelon(gram))
            rank_counts[i][rank] = rank_counts[i].get(rank, 0) + 1
            families[i].add(bytes(x for row in gram for x in row))
            grams.append(gram)
        product = [[sum(a * c for a, c in zip(row, col)) % P
                    for col in right_columns] for row in grams[0]]
        assert product == grams[1]
    assert all(counts == {0: 1, 12: 728} for counts in rank_counts)
    assert all(len(family) == 729 for family in families)
    print("each code has 729 matrices, 1 of rank 0 and 728 of rank 12")
    print("ambient right-multiplication identities checked = 729")


PAIRS = list(combinations(range(H), 2))


def vector(values):
    return [c for value in values for c in DIGITS[value]]


def congruence_checks():
    # Values of the alternating K-valued map on 15 pairs of F_3 basis vectors.
    # Shears (By)z - (Bz)y run over all B in End_F3(K).
    shears = []
    for i in range(H):
        for b in BASIS:
            images = [b if j == i else 0 for j in range(H)]
            shears.append(vector(ADD[mul(images[j], BASIS[k])][NEG[mul(images[k], BASIS[j])]]
                                 for j, k in PAIRS))
    shear_space = echelon(shears)
    assert len(shear_space) == 30
    original = [twist(BASIS[j], BASIS[k], 1) for j, k in PAIRS]
    twisted = [twist(BASIS[j], BASIS[k], TAU2) for j, k in PAIRS]
    assert all(any(reduce_row(vector(values), shear_space)) for values in (original, twisted))
    # A congruence must preserve the unique common six-dimensional isotropic space.
    # The cross pairing then forces y -> c sigma(y), with the same sigma on
    # output. The original map commutes with all six field automorphisms.
    assert all(FROB[i][value] == twist(FROB[i][BASIS[j]], FROB[i][BASIS[k]], 1)
               for i in range(H) for (j, k), value in zip(PAIRS, original))
    scalar_multiples = [vector(mul(b, val) for val in original) for b in BASIS]
    allowed = echelon(shears + scalar_multiples)
    assert len(allowed) == 36
    matches = 0
    for c in range(1, SIZE):
        images = [mul(c, e) for e in BASIS]
        transformed = vector(twist(images[j], images[k], TAU2) for j, k in PAIRS)
        matches += not any(reduce_row(transformed, allowed))
    assert matches == 0
    print("shear space dimension = 30, with all scalar multiples added = 36")
    print("congruence candidates surviving the matrix test = 0 of 728 scalars")

    # Independent test in multiplicative coordinates compares the three
    # Frobenius-pair coefficients, allowing arbitrary nonzero output scale.
    equal_odd = [c for c in range(1, SIZE)
                 if power(c, 3 + 27) == power(c, 3 + 243)]
    assert set(equal_odd) == {c for c in range(1, SIZE) if power(c, 9) == c}
    survivors = [c for c in equal_odd if mul(TAU2, power(c, 3 + 27)) == power(c, 9 + 81)]
    assert len(equal_odd) == 8 and not survivors
    print("field coefficient test, after two pairs = 8, after all three = 0")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so all certificate checks execute")
    matrix_checks()
    congruence_checks()
