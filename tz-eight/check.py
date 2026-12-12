"""Exact n=8 full-distance alternating-code checks. Python standard library."""

from itertools import combinations, product


P = 3
Q = 9
E = range(81)
NONZERO = range(1, 81)
BASIS = (1, 3, 9, 27)
DIGITS = [tuple((x // b) % P for b in BASIS) for x in E]


def pack(digits):
    return sum(x * b for x, b in zip(digits, BASIS))


def times_c(x):
    # c^4 + c^3 + 2 = 0.
    a, b, d, e = DIGITS[x]
    return pack((e, a, b, (d - e) % P))


EXP = [1]
for _ in range(79):
    EXP.append(times_c(EXP[-1]))
assert set(EXP) == set(NONZERO) and times_c(EXP[-1]) == 1
C = EXP[1]
LOG = {x: i for i, x in enumerate(EXP)}
ADD = [[pack((i + j) % P for i, j in zip(dx, dy)) for dy in DIGITS] for dx in DIGITS]
NEG = [pack((-i) % P for i in dx) for dx in DIGITS]
MUL = [[EXP[(LOG[x] + LOG[y]) % 80] if x and y else 0 for y in E] for x in E]
SUB = [[ADD[x][NEG[y]] for y in E] for x in E]
INV = [0] + [EXP[-LOG[x] % 80] for x in NONZERO]


def frob(x, exponent):
    return EXP[(LOG[x] * P**exponent) % 80] if x else 0


QPOWER = [frob(x, 2) for x in E]
F = {x for x in E if QPOWER[x] == x}
TRACE = [ADD[x][QPOWER[x]] for x in E]
assert len(F) == Q and set(TRACE) == F
UPPER = list(combinations(range(4), 2))


def f(x, y):
    return ADD[ADD[frob(x, 1)][frob(y, 1)]][QPOWER[y]]


def upper(x, y):
    return [0, x, y, y, MUL[C][QPOWER[x]], f(x, y)]


def reduce_row(row, basis):
    row = list(row)
    for i in sorted(basis):
        if row[i]:
            times = MUL[row[i]]
            row = [SUB[a][times[b]] for a, b in zip(row, basis[i])]
    return row


def echelon(rows):
    basis = {}
    for row in rows:
        row = reduce_row(row, basis)
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is not None:
            times = MUL[INV[row[pivot]]]
            basis[pivot] = [times[x] for x in row]
    return basis


def trace_matrix(values, twist):
    # Each E-coordinate contributes two F-coordinates in the basis (1,c).
    matrix = [[0] * 8 for _ in range(8)]
    polars = (1, C, MUL[C][C])
    for (i, j), h in zip(UPPER, values):
        h = MUL[twist][h]
        for a, b in product(range(2), repeat=2):
            entry = TRACE[MUL[h][polars[a + b]]]
            matrix[2 * i + a][2 * j + b] = entry
            matrix[2 * j + b][2 * i + a] = NEG[entry]
    return matrix


def flat(matrix):
    return bytes(x for row in matrix for x in row)


def multiplier_equations(grams):
    # The diagonal vanishes and the two opposite entries sum to zero in H T.
    equations = []
    for gram in grams:
        for i in range(8):
            for j in range(i, 8):
                eq = [0] * 64
                for k in range(8):
                    eq[8 * k + j] = gram[i][k]
                    if j != i:
                        eq[8 * k + i] = gram[j][k]
                equations.append(eq)
    return equations


def add_inner(a, b):
    value = 0
    for x, y in zip(a, b):
        value = ADD[value][MUL[x][y]]
    return value


def matrix_checks():
    parameters = [(x, 0) for x in BASIS] + [(0, y) for y in BASIS]
    dictionaries = [{}, {}]
    ambient = [set(), set()]
    f_ranks = []
    # Multiplication by c in the basis (1,c) over F9.
    coordinates = {ADD[a][MUL[C][b]]: (a, b) for a, b in product(F, repeat=2)}
    assert len(coordinates) == 81
    scalar = [[0] * 8 for _ in range(8)]
    for k in range(0, 8, 2):
        for j, y in enumerate((C, MUL[C][C])):
            scalar[k][k + j], scalar[k + 1][k + j] = coordinates[y]
    for index, factor in enumerate((1, C)):
        generators = [trace_matrix(upper(x, y), factor) for x, y in parameters]
        f_ranks.append(len(echelon(flat(m) for m in generators)))
        equations = multiplier_equations(generators)
        assert len(echelon(equations)) == 62
        assert all(x in F for row in equations for x in row)
        assert all(add_inner(row, flat(scalar)) == 0 for row in equations)
        for x, y in product(E, repeat=2):
            gram = trace_matrix(upper(x, y), factor)
            rank = len(echelon(gram))
            dictionaries[index][rank] = dictionaries[index].get(rank, 0) + 1
            ambient[index].add(flat(gram))
    assert dictionaries == [{0: 1, 8: 6560}] * 2
    assert all(len(code) == 6561 for code in ambient) and f_ranks == [6, 6]
    # Verify right multiplication for an additive generating set. The matrix
    # entries depend F3-linearly on the parameters, so these identities extend.
    columns = list(zip(*scalar))
    for x, y in parameters:
        source, target = [trace_matrix(upper(x, y), t) for t in (1, C)]
        assert [[add_inner(row, col) for col in columns] for row in source] == target
    print("each code has 6561 matrices, 1 of rank 0 and 6560 of rank 8")
    print("F9-span dimension = 6 of 28, F9-multiplier dimension = 2 of 64")
    print("size of intersection of the two codes =", len(ambient[0] & ambient[1]))
    span_e = echelon(upper(x, y) for x, y in parameters)
    assert len(span_e) == 4
    # The annihilator is spanned by p01 and p03-p12 in Plucker coordinates.
    # Check every projective point of the pencil for decomposability.
    solutions = []
    for a, b in [(1, b) for b in E] + [(0, 1)]:
        point = (a, 0, b, NEG[b], 0, 0)
        assert all(add_inner(point, vec) == 0 for vec in span_e.values())
        pf = ADD[SUB[MUL[point[0]][point[5]]][MUL[point[1]][point[4]]]][MUL[point[2]][point[3]]]
        if pf == 0:
            solutions.append((a, b))
    assert solutions == [(1, 0)]
    print("E-span dimension = 4 of 6, decomposable annihilator lines = 1 of 82")


def monomial_checks():
    # Normalize the transformed upper right block from c^sigma to c by the
    # common factor alpha; the target bottom right block uses det(Z)/c.
    # The y,y^9 terms in its diagonal relation force Z to be monomial.
    assert len(echelon([[y for y in BASIS], [QPOWER[y] for y in BASIS]])) == 2
    lines = [(1, r) for r in E] + [(0, 1)]
    # For distinct column directions (a,d) and (b,e), independence of
    # y and y^9 requires ad = be = 0. Test every ordered pair of directions.
    directions = [(v, w) for v, w in product(lines, repeat=2)
                  if v != w and MUL[v[0]][v[1]] == MUL[w[0]][w[1]] == 0]
    assert directions == [((1, 0), (0, 1)), ((0, 1), (1, 0))]
    # A scalar allowed in a congruence over F9 is absorbed by an E-scalar
    # change of input basis since every nonzero element of F9 is an E-square.
    assert F - {0} <= {MUL[t][t] for t in NONZERO}
    # N^t A is symmetric for all symmetric A only when N is scalar.
    # For A = [[a,b],[b,d]], the condition on (N11,N12,N21,N22)
    # is b*N11 - a*N12 + d*N21 - b*N22 = 0.
    assert len(echelon([[b, NEG[a], d, NEG[b]]
                        for a, b, d in ((1, 0, 0), (0, 1, 0), (0, 0, 1))])) == 3
    params = [(x, 0) for x in BASIS] + [(0, y) for y in BASIS]
    # Work modulo arbitrary shears from the symmetric upper right block.
    shears = echelon(([x for x, y in params], [y for x, y in params],
                      [QPOWER[x] for x, y in params]))
    assert len(shears) == 3
    source = [f(x, y) for x, y in params]
    for switched in (False, True):
        matches = 0
        cross = 0
        for sigma in range(4):
            conjugate = frob(C, sigma)
            for u, v in product(NONZERO, repeat=2):
                # u is the x (or x^9) coefficient and v is the y coefficient.
                if MUL[conjugate][MUL[v][v]] != MUL[C][MUL[u][QPOWER[u]]]:
                    continue
                residual = [f(MUL[u][QPOWER[x] if switched else x], MUL[v][y])
                            for x, y in params]
                # The source and transformed parameters have additive domain.
                # Evaluating a shear obstruction on its eight F3 generators suffices.
                possible = set()
                for w in NONZERO:
                    error = [SUB[z][MUL[w][b]] for z, b in zip(residual, source)]
                    if not any(reduce_row(error, shears)):
                        possible.add(w)
                for t in NONZERO:
                    # t = top-left entry of diagonal Z or bottom-left entry
                    # of antidiagonal Z. Recover all entries from u,v,t.
                    w = MUL[MUL[v][INV[u]]][MUL[t][t]]
                    if switched:
                        w = NEG[MUL[conjugate][w]]
                    w = MUL[w][INV[C]]
                    cross += 1
                    matches += w in possible
        assert cross == 51200 and matches == 0
    print("diagonal cross-block candidates = 51200, full candidates = 0")
    print("antidiagonal cross-block candidates = 51200, full candidates = 0")


def check(q):
    # Encode a+b*w as a+q*b, where w^2=d for a fixed base-field nonsquare d.
    d = next(a for a in range(1, q) if pow(a, (q - 1) // 2, q) == q - 1)
    elements = range(q * q)
    units = range(1, q * q)
    xy = [(x % q, x // q) for x in elements]
    add = [[(a + c) % q + q * ((b + e) % q) for c, e in xy] for a, b in xy]
    mul = [[(a * c + d * b * e) % q + q * ((a * e + b * c) % q)
            for c, e in xy] for a, b in xy]
    neg = [(-a) % q + q * ((-b) % q) for a, b in xy]
    bar = [a + q * ((-b) % q) for a, b in xy]

    def power(a, n):
        result = 1
        while n:
            if n % 2:
                result = mul[result][a]
            a = mul[a][a]
            n //= 2
        return result

    assert all(bar[x] == power(x, q) for x in elements)
    squares = {mul[t][t] for t in units}
    nonsquares = set(units) - squares
    for t in nonsquares:
        m = neg[power(t, q * q - 2)]
        b = power(m, (q - 1) // 2)
        assert m in nonsquares and mul[t][m] == neg[1]
        assert mul[b][b] == power(m, q - 1)
        assert mul[t][bar[mul[m][b]]] == b

    # The value at (1,0) forces a nonsquare leading coefficient. Multiplying
    # by a square normalizes it to A and changes none of the tests on lines.
    A = min(nonsquares)
    good = 0
    repeated = 0
    for B, C in product(elements, repeat=2):
        def at(z):
            return add[mul[add[mul[A][z]][B]][z]][C]

        if any(at(z) not in nonsquares for z in range(q)):
            continue
        if mul[B][B] == mul[4 % q][mul[A][C]]:
            repeated += 1
            continue
        # Projective proportionality to the coefficientwise q-conjugate.
        assert mul[A][bar[B]] == mul[B][bar[A]]
        assert mul[A][bar[C]] == mul[C][bar[A]]
        roots = [z for z in elements if at(z) == 0]
        assert len(roots) == 2 and bar[roots[0]] == roots[1]
        assert all(z >= q for z in roots)
        good += 1
    assert good == q * (q - 1) // 2 and repeated == q * (q - 1)
    print(f"q = {q}, nonsquare parameters satisfying both multiplier identities = {len(nonsquares)}")
    print(f"q = {q}, normalized quadratics = {len(elements)**2}, "
          f"nondegenerate passing = {good}, repeated-root passing = {repeated}")
    print(f"q = {q}, conjugate-proportional with exchanged roots = {good} of {good} nondegenerate cases")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so the checks execute")
    matrix_checks()
    monomial_checks()
    for prime in (3, 5):
        check(prime)
