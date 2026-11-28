"""Verify finite parking-word counts and certify the closest excursion-transform zeros.

Requires python-flint 0.9.0. The proof and derivation of the enclosures appear
in README.md. The verifier uses exact integers, rational Sturm chains, and
outward-rounded real and complex balls.
"""

from collections import Counter
from itertools import combinations_with_replacement, groupby, permutations, product
from math import comb, factorial, prod

from flint import acb, acb_poly, arb, ctx, fmpq_poly, fmpz


def check_boards(n):
    ranks = range(n)
    shuffles = list(permutations(ranks))
    arrangements = [0] * n
    boards = 0
    for b in combinations_with_replacement(ranks, n):
        if any(bj > j for j, bj in enumerate(b)):
            continue
        boards += 1
        multiplicity = prod(factorial(v) for v in Counter(b).values())
        area = sum(j-bj for j, bj in enumerate(b))
        columns = [set(range(bj, j)) for j, bj in enumerate(b)]
        # The two marked cells must have different rows as well as columns.
        ordered_pairs = sum(len(left)*len(right) - len(left & right)
                            for j, left in enumerate(columns)
                            for k, right in enumerate(columns) if j != k)
        first = second = 0
        counts = [0] * n
        for sigma in shuffles:
            d = sum(i in columns[j] for i, j in enumerate(sigma))
            actual = sum(b[j] > i for i, j in enumerate(sigma))
            if actual + d != sum(j > i for i, j in enumerate(sigma)):
                raise AssertionError(("coupling", b, sigma))
            counts[actual] += 1
            first += d
            second += d*(d-1)
        if n*first != len(shuffles)*area or n*(n-1)*second != len(shuffles)*ordered_pairs:
            raise AssertionError(("conditional moments", b))
        if ordered_pairs > area*area:
            raise AssertionError(("variance bound", b))
        for k, value in enumerate(counts):
            if value % multiplicity:
                raise AssertionError(("shuffle weight", b, k))
            arrangements[k] += value // multiplicity
    direct = [0] * n
    for word in product(ranks, repeat=n):
        if all(a <= i for i, a in enumerate(sorted(word))):
            direct[sum(a > i for i, a in enumerate(word))] += 1
    if direct != arrangements or sum(direct) != (n+1)**(n-1):
        raise AssertionError(("labelled law", n, direct, arrangements))
    return boards, sum(direct), direct


def check_rotations(n):
    modulus = n+1
    orbits = set()
    for word in product(range(modulus), repeat=n):
        representative = tuple((a-word[0]) % modulus for a in word)
        if representative in orbits:
            continue
        orbits.add(representative)
        good = []
        for shift in range(modulus):
            w = tuple((a+shift) % modulus for a in representative)
            sorted_w = sorted(w)
            if all(b <= j for j, b in enumerate(sorted_w)):
                good.append(w)
        if len(good) != 1:
            raise AssertionError(("rotation uniqueness", representative, good))
        area = sum(j-b for j, b in enumerate(sorted(good[0])))
        for shift in range(modulus):
            w = [(a+shift) % modulus for a in representative]
            discrepancies = [abs(modulus*sum(a < j for a in w)-n*j) for j in range(modulus+1)]
            if modulus*area > n*(2*max(discrepancies)+2*modulus):
                raise AssertionError(("area tail reduction", w, area))
    return len(orbits)


def moments(limit, m):
    paths = [1]
    values = [1]
    for step in range(1, limit + 1):
        following = [0] * (limit - step + 1)
        for dest in range(len(following)):
            for h in range(min(len(paths), dest + 2)):
                following[dest] += paths[h] * comb(m + dest + 1, dest - h + 1)
        values.append(following[0])
        paths = following
    return values


def distribution_rows(limit):
    table = [moments(limit, m) for m in range(limit + 1)]
    rows = []
    for n in range(limit + 1):
        coeffs = [sum((-1)**i * comb(n+1, i) * table[k-i][n] for i in range(k+1))
                  for k in range(n+1)]
        if n:
            if coeffs.pop() != 0 or coeffs[-1] != 1 or coeffs[0] != factorial(n):
                raise AssertionError(("endpoint coefficients", n, coeffs))
            if sum(coeffs) != (n+1)**(n-1) or min(coeffs) <= 0:
                raise AssertionError(("positivity or total count", n, coeffs))
        rows.append(coeffs)
    return rows


def distinct_root_counts(coeffs):
    """Count distinct real and nonreal roots using Sturm variations at infinity."""
    p = fmpq_poly(coeffs)
    if p.degree() < 1:
        return 0, 0
    squarefree = p // p.gcd(p.derivative())
    a, b = squarefree, squarefree.derivative()
    positive_infinity = []
    negative_infinity = []
    while a:
        sign = 1 if a.leading_coefficient() > 0 else -1
        positive_infinity.append(sign)
        negative_infinity.append(-sign if a.degree() % 2 else sign)
        if not b:
            break
        remainder = (-(a % b)).numer()
        a = b
        b = fmpq_poly(remainder // abs(remainder.content())) if remainder else fmpq_poly()

    def variations(signs):
        return sum(left != right for left, right in zip(signs, signs[1:]))

    real = variations(negative_infinity) - variations(positive_infinity)
    return real, squarefree.degree() - real


def taylor_polynomial(degree):
    scaled = [fmpz(0), fmpz(1)]
    factors = [arb(0), (2 * arb.pi()).sqrt() / 4, arb(1) / 24]
    coefficients = [arb(1)]
    for n in range(1, degree + 1):
        if n >= 2:
            conv = sum((scaled[j] * scaled[n - j] for j in range(1, (n + 1) // 2)), fmpz(0))
            center = scaled[n // 2] ** 2 if n % 2 == 0 else 0
            scaled.append(2 * (3 * n - 4) * scaled[-1] + 2 * conv + center)
        if n >= 3:
            k = n - 2
            factors.append(factors[k] / (16 * (3*k - 1) * (3*k + 1) * (3*k + 3)))
        coefficient = scaled[n] * factors[n]
        coefficients.append(-coefficient if n % 2 else coefficient)
    return acb_poly(coefficients)


def transform_tail(degree, radius):
    def majorant(j):
        return 2 * (arb(2) ** (arb(j) / 2)) * (1 + arb(j) / 2).gamma() * radius**j / arb(j+1).gamma()

    ratio = radius**2 / (degree + 2)
    assert ratio < 1
    return (majorant(degree + 1) + majorant(degree + 2)) / (1 - ratio)


def scaled_derivatives(poly, order):
    derivatives = [poly]
    for j in range(1, order + 1):
        derivatives.append(derivatives[-1].derivative() * (arb(1) / j))
    return derivatives


def check_winding(poly, radius, tail):
    arcs = 512
    order = 24
    step = 2 * arb.pi() / arcs
    width = radius * step
    margin = arb(3)
    ratio = width / margin
    # Cauchy on |w-z|=3 bounds all omitted terms in the shifted Taylor sum.
    majorant = abs(poly(-radius - margin))
    trunc = majorant * ratio ** (order + 1) / (1 - ratio)
    derivatives = scaled_derivatives(poly, order)
    values = []
    for j in range(arcs):
        z = radius * acb(0, j * step).exp()
        v = poly(z)
        variation = trunc
        for h in range(1, order + 1):
            variation += abs(derivatives[h](z)) * width**h
        assert v.abs_lower() > variation + tail, f"uncertified boundary arc {j}"
        values.append(v)
    turns = sum(((values[(j+1) % arcs] / v).arg() for j, v in enumerate(values)), arb(0))
    count = (turns / (2 * arb.pi())).unique_fmpz()
    assert count == 2
    return count


def check_local_disk(poly, z, r, tail):
    # The affine term dominates the constant term, all higher terms, and the
    # difference between the full transform and its Taylor polynomial.
    majorant = abs(poly(-arb(20)))
    ratio = r / 3
    remainder = majorant * ratio**2 / (1 - ratio)
    assert abs(z) + 3 < 20
    assert abs(z) + r < 17
    assert abs(poly.derivative()(z)) * r > abs(poly(z)) + remainder + tail


def check_rotation(n):
    spaces = n + 1
    trials = 0
    for word in product(range(spaces), repeat=n):
        counts = Counter(word)
        levels = [0]
        for index in range(spaces):
            levels.append(levels[-1] + counts[index] - 1)
        ring = levels[:-1]
        start = ring.index(min(ring))
        rotated = sorted((index - start) % spaces for index in word)
        if any(value > rank for rank, value in enumerate(rotated)):
            raise AssertionError("rotation did not give a parking word")
        actual = sum(rank - value for rank, value in enumerate(rotated))
        formula = sum(ring) - spaces * min(ring) - start
        if actual != formula:
            raise AssertionError((word, actual, formula))
        trials += 1
    return trials


def check_permutations(n):
    perms = list(permutations(range(n)))
    exc = {s: sum(j > i for i, j in enumerate(s)) for s in perms}
    eulerian = Counter(exc.values())
    for k in range(n):
        sliced = sum((-1)**j * comb(n+1, j) * (k+1-j)**n for j in range(k+2))
        if sliced != eulerian[k]:
            raise AssertionError(("slice", n, k))
    boards = 0
    for board in combinations_with_replacement(range(n), n):
        if any(value > rank for rank, value in enumerate(board)):
            continue
        cells = [(i, j) for j, b in enumerate(board) for i in range(b, j)]
        hits = {s: sum(board[j] <= i < j for i, j in enumerate(s)) for s in perms}
        expected, forced = Counter(), Counter()
        for s in perms:
            expected[(exc[s], hits[s])] += n * hits[s]
            for i, j in cells:
                values = list(s)
                k = s.index(j)
                values[i], values[k] = values[k], values[i]
                t = tuple(values)
                forced[(exc[t], hits[t])] += 1
                if max(abs(exc[t]-exc[s]), abs(hits[t]-hits[s])) > 2:
                    raise AssertionError("transposition changed more than two hits")
        if expected != forced:
            raise AssertionError(("forced-cell identity", n, board))
        boards += 1
    return boards


def main():
    words = sum(check_rotation(n) for n in range(1, 6))
    boards = sum(check_permutations(n) for n in range(1, 6))
    print(f"rate replay: {words} circular words, {boards} boards")
    if not __debug__:
        raise RuntimeError("run without -O so every interval comparison is checked")
    board_limit = 6
    orbit_limit = 5
    boards = words = orbits = 0
    max_length = 55
    rows = distribution_rows(max_length)
    for n in range(1, board_limit + 1):
        board_count, word_count, counts = check_boards(n)
        assert counts == rows[n]
        boards += board_count
        words += word_count
        if n <= orbit_limit:
            orbit_count = check_rotations(n)
            assert orbit_count == word_count
            orbits += orbit_count
    print(f"n <= {board_limit}: {boards} sorted boards, {words} labelled parking words")
    print(f"n <= {orbit_limit}: {orbits} circular orbits")

    observed = []
    for n, row in enumerate(rows[1:], 1):
        real, nonreal = distinct_root_counts(row)
        assert real + nonreal == n - 1
        observed.append(nonreal)
    previous = 0
    for nonreal, group in groupby(observed):
        last = previous + sum(1 for _ in group)
        span = str(last) if previous + 1 == last else f"{previous+1}..{last}"
        print(f"n = {span}: {nonreal} distinct nonreal zeros")
        previous = last
    assert observed == [0]*16 + [2]*13 + [4]*14 + [6]*11 + [8]

    ctx.prec = 256
    degree = 1200
    boundary = 17
    p = taylor_polynomial(degree)
    tail = transform_tail(degree, arb(boundary))
    assert tail < arb(10) ** -50
    count = check_winding(p, arb(boundary), tail)
    real, imag = "-10.2242345616069", "12.8081874189490"
    center = acb(arb(real), arb(imag))
    digits = 10
    r = arb(10) ** -digits
    check_local_disk(p, center, r, tail)
    lower, upper = "16.3885520204", "16.3885520207"
    assert abs(center) - r > arb(lower)
    assert abs(center) + r < arb(upper)
    print(f"zeros in |z| < {boundary}: {count}")
    print(f"conjugate disk centers: {real} +/- {imag}i, radius 1e-{digits}")
    print(f"nearest modulus: {lower} < rho < {upper}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run python check.py without optimization to execute the assertions.")
    main()
