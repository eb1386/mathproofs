"""Reproduce the two finite witnesses with standard-library integer arithmetic."""

from collections import Counter
from itertools import combinations


def quadratic(n, coefficients, linear_bit_zero=False):
    terms = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    assert len(terms) == len(coefficients)
    table = []
    for x in range(1 << n):
        value = (x & 1) if linear_bit_zero else 0
        for monomial, coefficient in zip(terms, coefficients):
            if (x & monomial) == monomial:
                value ^= coefficient
        table.append(value)
    return table


def anf(values):
    coeff = list(values)
    width = 1
    while width < len(coeff):
        for j in range(len(coeff)):
            if j & width:
                coeff[j] ^= coeff[j ^ width]
        width *= 2
    return coeff


def walsh(values):
    spectrum = [1 - 2 * bit for bit in values]
    size = len(spectrum)
    width = 1
    while width < size:
        for start in range(0, size, 2 * width):
            for i in range(start, start + width):
                low, high = spectrum[i], spectrum[i + width]
                spectrum[i], spectrum[i + width] = low + high, low - high
        width *= 2
    return spectrum


def plane_profile(table, u):
    size = len(table)
    hyperplane = [x for x in range(size) if not (x & u).bit_count() % 2]
    counts = [0] * size
    for a, b in combinations(hyperplane[1:], 2):
        if b < (a ^ b):
            counts[table[0] ^ table[a] ^ table[b] ^ table[a ^ b]] += 1
    assert counts[0] == 0
    assert sum(counts) == (len(hyperplane) - 1) * (len(hyperplane) - 2) // 6
    assert all(count % 2 for count in counts[1:])
    return dict(sorted(Counter(counts[1:]).items()))


def check_apn(table):
    size = len(table)
    assert max(j.bit_count() for j, value in enumerate(anf(table)) if value) == 2
    for a in range(1, size):
        values = Counter(table[x] ^ table[x ^ a] for x in range(size))
        assert len(values) == size // 2 and set(values.values()) == {2}


def check_numbered_claim(table, u):
    size = len(table)
    n = (size - 1).bit_length()
    assert u & (size // 2)
    # A linear coordinate system on H, obtained by solving for its last bit.
    H = [x | (((u & x).bit_count() % 2) << (n - 1)) for x in range(size // 2)]
    assert len(set(H)) == size // 2 and all((u & x).bit_count() % 2 == 0 for x in H)
    indicator = []
    amplitudes = Counter()
    for b in range(size):
        component = [(b & table[x]).bit_count() % 2 for x in H]
        amplitude = max(map(abs, walsh(component)))
        amplitudes[amplitude] += 1
        near_bent = amplitude == 1 << (n // 2)
        indicator.append(int(near_bent))
        # For a quadratic scalar function, nonzero radical size times |H|
        # equals squared Walsh amplitude. Compute the radical from derivatives.
        radical_size = sum(
            all(component[a] ^ component[0] == component[(1 << i) ^ a] ^ component[1 << i]
                for i in range(n - 1))
            for a in range(len(H))
        )
        assert amplitude * amplitude == len(H) * radical_size
    coeff = anf(indicator)
    support = [mask for mask, bit in enumerate(coeff) if bit]
    degree = max(mask.bit_count() for mask in support)
    top = [mask for mask in support if mask.bit_count() == degree]
    # Verify the full top layer by its defining subset sums.
    for mask in range(size):
        if mask.bit_count() >= degree:
            assert coeff[mask] == sum(indicator[x] for x in range(size) if mask & x == x) % 2
    assert n == 8 and sum(indicator) == 234 and degree == 6
    print(f"restricted Walsh amplitudes = {dict(sorted(amplitudes.items()))}")
    print(f"near-bent masks = {sum(indicator)}, indicator degree = {degree}, claimed degree = {n-1}")
    print(f"degree-six coefficient masks = {top}")


def main():
    seven = quadratic(7, [1, 2, 4, 8, 16, 64, 4, 6, 16, 24, 44,
                          8, 32, 64, 53, 64, 97, 69, 42, 110, 111])
    eight = quadratic(8, [7, 13, 25, 49, 97, 193, 131, 2, 50, 47, 229,
                          76, 128, 4, 100, 93, 203, 152, 8, 200, 185, 151,
                          16, 146, 115, 32, 38, 64], linear_bit_zero=True)
    for table, u, expected in [
        (eight, 254, {7: 30, 9: 84, 11: 84, 13: 42, 15: 14, 21: 1}),
        (seven, 77, {3: 24, 5: 75, 7: 24, 9: 4}),
    ]:
        check_apn(table)
        counts = plane_profile(table, u)
        assert counts == expected
        n = (len(table) - 1).bit_length()
        print(f"n = {n}, u = {u}, quadratic degree = 2, APN directions = {len(table)-1}")
        print(f"plane multiplicity histogram = {counts}, adjoint at u = 0")
        if n == 8:
            check_numbered_claim(table, u)


if __name__ == "__main__":
    main()
