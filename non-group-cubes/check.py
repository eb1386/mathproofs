"""Exact controls for Krčadinac's questions on smaller and larger non-group cubes."""

from itertools import combinations, product


def pencil_cube():
    # Each nibble is the image of a basis vector, least-significant first.
    basis = (0x8421, 0x3842, 0x125C, 0x4186)
    matrices = [0]
    for matrix in basis:
        matrices += [a ^ matrix for a in matrices]

    def linear(matrix, y):
        value = 0
        for bit in range(4):
            if y & (1 << bit):
                value ^= (matrix >> (4 * bit)) & 15
        return value

    products = [[linear(matrix, y) for y in range(1, 16)] for matrix in matrices[1:]]
    nonzero = set(range(1, 16))
    assert all(set(row) == nonzero for row in products)
    assert all(set(col) == nonzero for col in zip(*products))
    return [[[int((w & z).bit_count() % 2 == 0) for z in range(1, 16)]
             for w in row] for row in products]


def oriented(cube, axis, i, j, t):
    if axis == 0:
        return cube[t][i][j]
    if axis == 1:
        return cube[i][t][j]
    return cube[i][j][t]


def check_design(cube, k, lam):
    """Check every ordered slice in all three directions, both rows and columns."""
    v = len(cube)
    for axis in range(3):
        lines = [[sum(oriented(cube, axis, i, j, t) << t for t in range(v))
                  for j in range(v)] for i in range(v)]
        assert all(line.bit_count() == k for row in lines for line in row)
        for section in [*lines, *zip(*lines)]:
            assert all((a & b).bit_count() == lam for a, b in combinations(section, 2))
        yield lines


def normalized_loop(table):
    symbols = set(table[0])
    assert len(symbols) == len(table)
    assert all(set(row) == symbols for row in table)
    assert all(set(col) == symbols for col in zip(*table))
    row = {r[0]: i for i, r in enumerate(table)}
    col = {v: j for j, v in enumerate(table[0])}
    order = sorted(symbols)
    label = {v: i for i, v in enumerate(order)}
    return [[label[table[row[a]][col[b]]] for b in order] for a in order]

RECTANGLES = [
    ((1, 8, 8, 1), (2, 1, 1, 2)),
    ((1, 4, 8, 9), (2, 1, 1, 2)),
    ((1, 6, 2, 4), (2, 1, 1, 2)),
]


def check_15():
    witnesses = []
    for axis, table in enumerate(check_design(pencil_cube(), 7, 3)):
        def corners(rectangle):
            a, b, c, d = (i-1 for i in rectangle)
            return table[a][c], table[b][c], table[a][d], table[b][d]

        first, second = (corners(r) for r in RECTANGLES[axis])
        assert first[:3] == second[:3] and first[3] != second[3]
        loop = normalized_loop(table)
        for x, y, z in product(range(15), repeat=3):
            left, right = loop[loop[x][y]][z], loop[x][loop[y][z]]
            if left != right:
                witnesses.append((x, y, z, left, right))
                break
        else:
            raise AssertionError("associative reconstruction")
    assert len(witnesses) == 3
    print("15 points, 45 symmetric (15,7,3) slices.")
    print("Three nonassociativity witnesses (x,y,z,left,right):", witnesses)


def check_31():
    """Independently recover the matrix pencil from Knuth's field formula."""
    def multiply(x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            x <<= 1
            if x & 32:
                x ^= 0x25  # X^5 + X^2 + 1
            y >>= 1
        return result

    traces = []
    for element in range(32):
        power, trace = element, 0
        for _ in range(5):
            trace ^= power
            power = multiply(power, power)
        assert power == element and trace in (0, 1)
        traces.append(trace)

    def knuth(x, y):
        correction = (traces[x] * y) ^ (traces[y] * x)
        return multiply(x, y) ^ multiply(correction, correction)

    matrices = [sum(knuth(1 << i, 1 << j) << (5*j) for j in range(5)) for i in range(5)]
    assert matrices == [0x1D1D0C1, 0x5A2086, 0xAAC114, 0x1955683, 0xDCA8BD]
    cube = [[[int((knuth(x, y) & z).bit_count() % 2 == 0) for z in range(1, 32)]
             for y in range(1, 32)] for x in range(1, 32)]
    for axis, lines in enumerate(check_design(cube, 15, 7)):
        a, b, c, d = (0, 17, 1, 10) if axis == 2 else (0, 17, 7, 30)
        assert lines[a][c] == lines[1][0]
        assert lines[b][c] == lines[0][0]
        assert lines[a][d] == lines[1][1]
        assert lines[b][d] != lines[0][1]
    print("31 points, 93 symmetric (31,15,7) slices, three quadrangle violations.")


if __name__ == '__main__':
    check_15()
    check_31()
