"""Check integer Gram matrices and the four-level examples using only Python."""

from itertools import product
from math import gcd


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def small_prime(n):
    return next(i for i in range(2, n + 1) if n % i == 0)


def coarse(s, x, y):
    # Four pairwise uniform columns on F4^2 or (F4 x F3)^2.
    # In F4, multiplication by a root of X^2+X+1 permutes 1,2,3 cyclically.
    if s in (4, 12):
        b = s // 4
        x4, xb = divmod(x, b)
        y4, yb = divmod(y, b)
        times_alpha = (0, 2, 3, 1)
        return (x, y, b * (x4 ^ y4) + (xb + yb) % b,
                b * (x4 ^ times_alpha[y4]) + (xb + 2 * yb) % b)
    return (x, y, (x + y) % s)


def determinant_mod(matrix, p):
    matrix = [[x % p for x in row] for row in matrix]
    det = 1
    for j in range(len(matrix)):
        pivot = next((i for i in range(j, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            return 0
        if j != pivot:
            matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
            det = -det
        value = matrix[j][j]
        det = det * value % p
        for i in range(j + 1, len(matrix)):
            mult = matrix[i][j] * pow(value, -1, p)
            for k in range(j, len(matrix)):
                matrix[i][k] = (matrix[i][k] - mult * matrix[j][k]) % p
    return det % p


def check(s, u):
    m = len(coarse(s, 0, 0))
    pairs = [(i, j) for i in range(m) for j in range(m) if i != j]
    hist = {(i, j): [0] * s**3 for i, j in pairs}
    gram = [[0] * m for _ in range(m)]
    for x, y, t, copy in product(range(s), range(s), range(s), range(u)):
        c = coarse(s, x, y)
        # Offsets can depend on the coarse row, the factor, and the replicate.
        f = [(t + i * x + i * i * y + copy * i) % s for i in range(m)]
        v = [int(a == 0) * (s * int(b == 0) - 1) for a, b in zip(c, f)]
        for i, j in pairs:
            hist[i, j][(c[i] * s + f[i]) * s + c[j]] += 1
            gram[i][j] += v[i] * v[j]
        for i in range(m):
            gram[i][i] += v[i] ** 2
    require(all(set(counts) == {u} for counts in hist.values()), "mixed projections")
    g = gcd(s, u)
    p = small_prime(s // g)
    require(all(x % (s * g) == 0 for row in gram for x in row), "Gram scaling")
    normalized = [[v // (s * g) for v in row] for row in gram]
    b = u // g
    require(all(normalized[i][j] % p == (0 if i == j else -b) % p
                for i in range(m) for j in range(m)), "reduced entries")
    det = determinant_mod(normalized, p)
    require(det == pow(b, m, p) * (1 - m) % p, "wrong determinant residue")
    print(f"s={s} u={u} rows={s**3*u} factors={m} ordered cells={len(pairs)*s**3} "
          f"gcd={g} prime={p} reduced determinant={det}")


def check_four_levels(columns, runs, width):
    """Check every ordered 4-by-2 projection directly from the displayed labels."""
    require(len(columns) == width, "four-level witness width")
    require(all(len(col) == runs and set(col) == set(range(4)) for col in columns),
            "four-level witness rows or labels")
    index = runs // 8
    cells_checked = 0
    for i, first in enumerate(columns):
        for j, second in enumerate(columns):
            if i == j:
                continue
            cells = [0] * 8
            for full, other in zip(first, second, strict=True):
                cells[2 * full + other // 2] += 1
            require(cells == [index] * 8, "four-level projected counts")
            cells_checked += len(cells)
    print(f"{runs} runs, {len(columns)} factors, {cells_checked} ordered cells, "
          f"count per cell = {index}")


def paley_columns(q):
    """Double each row of the normalized Paley array for the primes below."""
    squares = {x * x % q for x in range(1, q)}
    columns = []
    for y in range(q):
        coarse = [1] + [int(x != y and (x - y) % q not in squares) for x in range(q)]
        columns.append([2 * level + bit for level in coarse for bit in (0, 1)])
    return columns


def even_index_columns():
    """Nine factors on 16 runs represented as pairs in two binary planes."""
    columns = []
    for x, y in product(range(1, 4), repeat=2):
        column = []
        for r, s in product(range(4), repeat=2):
            fine = (x & r).bit_count() % 2
            coarse = (fine + (y & s).bit_count()) % 2
            column.append(2 * coarse + fine)
        columns.append(column)
    return columns


if __name__ == "__main__":
    for q in (3, 11, 19):
        check_four_levels(paley_columns(q), 2 * (q + 1), q)
    check_four_levels(even_index_columns(), 16, 9)
    for alphabet, index in [(4, 2), (6, 2), (8, 4), (12, 6), (18, 12)]:
        check(alphabet, index)
