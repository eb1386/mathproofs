"""Verify the seven-vertex witness with the Python standard library."""

from itertools import combinations, permutations, product
from math import isqrt


def main():
    vertices = tuple(range(7))
    edges = set(combinations(range(5), 2)) - {(0, 1)}
    edges.update({(0, 5), (5, 6), (1, 6)})

    def colorable(remaining, k):
        position = {v: i for i, v in enumerate(remaining)}
        pairs = [(position[a], position[b]) for a, b in edges if a in position and b in position]
        return any(all(c[i] != c[j] for i, j in pairs)
                   for c in product(range(k), repeat=len(remaining)))

    chi = next(k for k in range(1, 8) if colorable(vertices, k))
    tau = next(k for k in range(8) if any(
        colorable(tuple(v for v in vertices if v not in removed), 2)
        for removed in combinations(vertices, k)
    ))
    odd_cycles = []
    for length in (3, 5, 7):
        for subset in combinations(vertices, length):
            for tail in permutations(subset[1:]):
                if tail[0] > tail[-1]:
                    continue
                cycle = (subset[0],) + tail
                if all(tuple(sorted((a, b))) in edges for a, b in zip(cycle, cycle[1:] + cycle[:1])):
                    odd_cycles.append(frozenset(cycle))

    disjoint = sum(a.isdisjoint(b) for a, b in combinations(odd_cycles, 2))
    n = len(vertices)
    bound = (1 + isqrt(16*n - 15)) // 4
    if not (chi == 4 and odd_cycles and disjoint == 0 and tau > bound):
        raise AssertionError((n, chi, odd_cycles, disjoint, tau, bound))
    print(f"n = {n}, chromatic number = {chi}, transversal = {tau}, proposed bound = {bound}")
    print(f"odd cycles = {len(odd_cycles)}, vertex-disjoint pairs = {disjoint}")


if __name__ == "__main__":
    main()
