"""Exact seven-variable control for Ficarra's Section 5. Requires NumPy."""
from functools import cache
from itertools import combinations, permutations
from math import comb

import numpy as np


def require(condition, message):
    if not condition:
        raise ValueError(message)


@cache
def vertex_splits(family):
    """Each bit mask is the support of a distinct uniform generator."""
    if len(family) <= 1:
        return True
    support = 0
    for word in family:
        support |= word
    for index in range(support.bit_length()):
        bit = 1 << index
        if not support & bit:
            continue
        left = tuple(sorted(word ^ bit for word in family if word & bit))
        right = tuple(word for word in family if not word & bit)
        if all(any(divisor & word == divisor for divisor in left) for word in right):
            if vertex_splits(left) and vertex_splits(right):
                return True
    return False


def shadow(family):
    result = set()
    for word in family:
        for i in range(word.bit_length()):
            if word & (1 << i):
                result.add(word ^ (1 << i))
    return tuple(sorted(result))


def omission_indices(rank, count):
    """Unrank a fixed-size subset of the 35 degree-four monomials in colex order."""
    result = []
    upper = 34
    for j in range(count, 0, -1):
        while comb(upper, j) > rank:
            upper -= 1
        result.append(upper)
        rank -= comb(upper, j)
        upper -= 1
    require(rank == 0, "incomplete combinatorial unranking")
    return np.asarray(result, dtype=int)


def check():
    layer = [sum(1 << i for i in s) for s in combinations(range(7), 4)]
    first, second = 0b111, 0b1011
    example = tuple(sorted(w for w in layer if w & first != first and w & second != second))
    sizes = []
    for _ in range(5):
        require(vertex_splits(example), "example failed to split")
        sizes.append(len(example))
        example = shadow(example)
    require(sizes == [28, 33, 21, 7, 1], "example layer sizes")
    print("on seven variables the five generator counts are " + ", ".join(map(str, sizes)))

    index = {w: i for i, w in enumerate(layer)}
    actions = []
    for perm in permutations(range(7)):
        images = [sum(1 << perm[i] for i in range(7) if w & (1 << i)) for w in layer]
        actions.append([index[w] for w in images])
    actions = np.asarray(actions, dtype=np.uint8)
    ranks = np.asarray([[comb(i, j) for i in range(35)] for j in range(8)], dtype=np.int32)
    total_orbits = total_labeled = 0
    for count in range(8):
        touched = np.zeros(comb(35, count), dtype=bool)
        for rank in range(len(touched)):
            if touched[rank]:
                continue
            omitted = omission_indices(rank, count)
            images = np.sort(actions[:, omitted], axis=1)
            image_ranks = np.zeros(len(actions), dtype=np.int32)
            for j in range(count):
                image_ranks += ranks[j + 1, images[:, j]]
            orbit = np.unique(image_ranks)
            require(orbit[0] == rank and not touched[orbit].any(), "overlapping orbits")
            touched[orbit] = True
            removed = set(omitted.tolist())
            family = tuple(sorted(w for i, w in enumerate(layer) if i not in removed))
            for order in range(5):
                require(vertex_splits(family), (count, rank, order))
                family = shadow(family)
            total_orbits += 1
            total_labeled += len(orbit)
        require(touched.all(), "incomplete orbit enumeration")
    require(total_labeled == sum(comb(35, j) for j in range(8)), "labeled count")
    require(total_orbits == 2459, "orbit count")
    print(f"all five shadows split for {total_labeled:,} labeled families")
    print(f"{total_orbits:,} families up to permuting the seven variables")


if __name__ == "__main__":
    check()
