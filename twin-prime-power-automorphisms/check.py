"""Exact finite checks for the twin-prime-power incidence structure."""

import argparse
from itertools import combinations, product
from math import gcd


class Field:
    """Polynomial basis over a prime field, with monic modulus given low terms first."""

    def __init__(self, prime, modulus=()):
        self.p = prime
        self.modulus = modulus
        self.degree = len(modulus) or 1
        self.size = prime ** self.degree
        self.elements = range(self.size)
        self.digits = [
            [(x // prime**i) % prime for i in range(self.degree)]
            for x in self.elements
        ]
        for x in range(1, self.size):
            assert len({self.mul(x, y) for y in self.elements}) == self.size
        squares = {self.mul(x, x) for x in range(1, self.size)}
        assert len(squares) == (self.size - 1) // 2
        chi = [0] + [1 if x in squares else -1 for x in range(1, self.size)]
        self.diff = [[chi[self.sub(x, y)] for y in self.elements] for x in self.elements]

    def encode(self, coefficients):
        return sum((c % self.p) * self.p**i for i, c in enumerate(coefficients))

    def sub(self, x, y):
        return self.encode([a - b for a, b in zip(self.digits[x], self.digits[y])])

    def mul(self, x, y):
        terms = [0] * (2 * self.degree - 1)
        for i, a in enumerate(self.digits[x]):
            for j, b in enumerate(self.digits[y]):
                terms[i + j] += a * b
        for i in reversed(range(self.degree, len(terms))):
            for j, coefficient in enumerate(self.modulus):
                terms[i - self.degree + j] -= coefficient * terms[i]
        return self.encode(terms[:self.degree])


def incident(f, g, point, block):
    x, y = point
    a, b = block
    return y == b or f.diff[x][a] * g.diff[y][b] == 1


def coordinate_tests(f, g):
    q, s = f.size, g.size
    # The third block class sees translates of each of the two residue classes.
    profiles = {
        tuple(a for a in f.elements if f.diff[x][a] == sign)
        for x in f.elements for sign in (-1, 1)
    }
    assert len(profiles) == 2 * q
    for y, y1 in combinations(g.elements, 2):
        equal_levels = sum(g.diff[y][z] == g.diff[y1][z]
                           for z in g.elements if z != y and z != y1)
        assert equal_levels == (s - 3) // 2
    # Translation invariance covers every ordered pair of distinct centers.
    center = (0, 0)
    for point in product(f.elements, g.elements):
        mutual = incident(f, g, center, point) and incident(f, g, point, center)
        assert mutual == (point[1] == 0)
    for x in f.elements:
        section = [y for y in g.elements if incident(f, g, (x, y), center)]
        assert len(section) == (1 if x == 0 else (s + 1) // 2)
    for y in g.elements:
        size = sum(incident(f, g, (x, y), center) for x in f.elements)
        assert size == (q if y == 0 else (q - 1) // 2)


def small_multipliers(f, g):
    support = {x for x in range(15) if incident(f, g, (x % 3, x % 5), (0, 0))}
    assert support == {0, 1, 2, 4, 5, 8, 10}
    # In F16 with z^4=z+1, these exponents are exactly the nonzero trace-zero
    # elements. Translation of exponents gives the binary projective hyperplanes.
    powers = []
    value = 1
    for _ in range(15):
        powers.append(value)
        value <<= 1
        if value & 16:
            value ^= 0b10011
    assert value == 1 and set(powers) == set(range(1, 16))
    trace_zero = {j for j in range(15) if
                  powers[j] ^ powers[2*j % 15] ^ powers[4*j % 15] ^ powers[8*j % 15] == 0}
    assert support == trace_zero
    translates = {frozenset((x + a) % 15 for x in support) for a in range(15)}
    found = [k for k in range(15) if gcd(k, 15) == 1
             and frozenset(k * x % 15 for x in support) in translates]
    assert found == [1, 2, 4, 8]


def automorphism_orders(f, g):
    """BLISS counts automorphisms of the two graphs, preserving each side."""
    import igraph

    points = list(product(f.elements, g.elements))
    v = len(points)
    core = [[incident(f, g, x, a) for a in points] for x in points]
    design = igraph.Graph(2 * v, [
        (i, v + j) for i in range(v) for j in range(v) if core[i][j]
    ])
    design_order = design.count_automorphisms(color=[0] * v + [1] * v)

    n = v + 1
    # All-positive border, with signs +1 exactly on incident pairs in the core.
    signs = [[False] * n] + [[False] + [not entry for entry in row] for row in core]
    for i, j in combinations(range(n), 2):
        assert sum(a != b for a, b in zip(signs[i], signs[j])) == n // 2
    edges = [
        (2 * i + a, 2 * n + 2 * j + (a ^ signs[i][j]))
        for i in range(n) for j in range(n) for a in range(2)
    ]
    doubled = igraph.Graph(4 * n, edges)
    signed_order = doubled.count_automorphisms(color=[0] * (2 * n) + [1] * (2 * n))
    return design_order, signed_order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--groups", action="store_true",
                        help="also compute the three small design and matrix groups (igraph)")
    args = parser.parse_args()
    prime_fields = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    fields = {p: Field(p) for p in prime_fields}
    fields.update({9: Field(3, (1, 0)), 25: Field(5, (2, 0)), 27: Field(3, (1, 2, 0))})
    small_multipliers(fields[3], fields[5])
    print("period 15 multipliers: 1 2 4 8")
    # Signed group orders in Ó Catháin and Stafford, Table 1.
    published = {5: 840, 7: 6048, 9: 15840, 11: 17160, 17: 93024,
                 23: 607200, 25: 2527200, 27: 1710072, 29: 755160}
    for q, order in published.items():
        f, g = fields[q], fields[q + 2]
        coordinate_tests(f, g)
        assert q * g.size * (q - 1) * (g.size - 1) * f.degree * g.degree == order
    print("coordinate recovery: all 9 source-table cases")
    if args.groups:
        expected = {3: (20160, 10321920), 5: (420, 840), 7: (3024, 6048)}
        for q, pair in expected.items():
            result = automorphism_orders(fields[q], fields[q + 2])
            assert result == pair, (q, pair, result)
            print(f"fields {q},{q+2}: design {result[0]}, matrix {result[1]}")


if __name__ == "__main__":
    main()
