"""Check the five-bit witness and the eight-symbol calculation in the family proof."""

from collections import Counter
from itertools import permutations
from math import factorial, lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def difference_table(permutation):
    size = len(permutation)
    require(set(permutation) == set(range(size)), "not a permutation")
    table = []
    for shift in range(size):
        row = [0] * size
        for x, value in enumerate(permutation):
            row[value ^ permutation[x ^ shift]] += 1
        table.append(tuple(row))
    return tuple(table)


def displacements(permutation):
    return Counter(x ^ value for x, value in enumerate(permutation))


def cycle_order(permutation):
    unseen = set(range(len(permutation)))
    lengths = []
    while unseen:
        start = min(unseen)
        x = start
        length = 0
        while x in unseen:
            unseen.remove(x)
            length += 1
            x = permutation[x]
        require(x == start, "orbit did not close")
        lengths.append(length)
    return lcm(*lengths)


def conjugate(permutation, shift):
    return tuple(permutation[x ^ shift] ^ shift for x in range(len(permutation)))


def main():
    seed = (0, 1, 3, 4, 2, 6, 7, 5)
    other = tuple(v ^ 1 for v in seed)
    first, second = (p + tuple(range(8, 32)) for p in (seed, other))
    table = difference_table(first)
    require(table == difference_table(second), "different labeled tables")
    require(len(set(table)) == 32, "two rows coincide")
    diagonal = [row[a] for a, row in enumerate(table)]
    require(min(diagonal) == 20, "unexpected smallest diagonal entry")
    matches = sum(all(second[x] == first[x ^ c] ^ d for x in range(32))
                  for c in range(32) for d in range(32))
    require(matches == 0, "unexpected input and output translation")
    orders = cycle_order(first), cycle_order(second)
    require(orders == (3, 4), "cycle orders differ from the witness")
    print(f"{len(table) ** 2} equal table entries, {len(set(table))} distinct rows")
    print(f"permutation orders = {orders[0]} and {orders[1]}")
    print(f"{matches} matching translations out of {32 ** 2}")
    print(f"smallest diagonal entry = {min(diagonal)} out of 32")

    local_table, histogram = difference_table(seed), displacements(seed)
    local = {p for p in permutations(range(8))
             if displacements(p) == histogram and difference_table(p) == local_table}
    orbits = [{conjugate(p, h) for h in range(8)} for p in (seed, other)]
    require(all(len(o) == 8 for o in orbits) and orbits[0].isdisjoint(orbits[1])
            and orbits[0] | orbits[1] == local, "local orbit classification failed")
    print(f"{factorial(8)} local permutations examined, {len(local)} matches")
    print(f"five-bit table class = {32 * 4 * len(local)} permutations in {len(orbits)} translation classes")


if __name__ == "__main__":
    main()
