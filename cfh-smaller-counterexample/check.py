"""Exact flag and dual gamma calculation for the 22,721,911-point example.

Usage: python check.py
Requires Python 3.9 or later, standard library only.
"""
from functools import cache
from itertools import combinations
from math import comb


Q = 17
LAYERS = 16
AUXILIARY = 4199
RANKS = (1, 2, 3, 4)
EXPECTED_GAMMA = (
    14166516583494412410840, 6239646023023984822814, 687066611775176582807,
)
EXPECTED_AUGMENTED = (
    14166516583494412410840, 6242464691631896594524, 687712371018773097411,
)


@cache
def gaussian(d, i):
    if not 0 <= i <= d:
        return 0
    if i == 0 or i == d:
        return 1
    return gaussian(d-1, i-1) + Q**i * gaussian(d-1, i)


@cache
def geometric_flats(rank, layers, selected):
    """Return (inner rank, inner layer count, multiplicity) for each flat type."""
    if selected == 0:
        return ((0, 0, 1),)
    if selected > rank:
        return ()
    if rank == 1:
        return ((1, Q, 1),)
    dimension, k = rank-1, selected-1
    if layers == Q:
        return ((selected, Q, Q**(dimension-k) * gaussian(dimension, k)),)
    horizontal = (layers * Q**(dimension-1-k) * gaussian(dimension-1, k)
                  if k < dimension else 0)
    tilted = Q**(dimension-k) * (gaussian(dimension, k)-gaussian(dimension-1, k))
    return ((selected, Q, horizontal), (selected, layers, tilted))


@cache
def flags(rank, layers, free_points, selected):
    if not selected:
        return 1
    top = selected[-1]
    count = 0
    for i in range(max(0, top-free_points), min(rank, top)+1):
        auxiliary_choices = comb(free_points, top-i)
        for inner_rank, inner_layers, flats in geometric_flats(rank, layers, i):
            if flats:
                count += flats * auxiliary_choices * flags(
                    inner_rank, inner_layers, top-i, selected[:-1]
                )
    return count


def subsets(ranks):
    return (s for k in range(len(ranks)+1) for s in combinations(ranks,k))


def flag_table(layers, auxiliary):
    blocks = auxiliary * Q**9
    table = {}
    for selected in subsets(RANKS):
        count = flags(7, layers, auxiliary, selected)
        if 4 in selected:
            lower = selected[:-1]
            # Replace the old rank-four flats contained in each block by that
            # one block. Its proper lower intervals up to rank three persist.
            inserted = flags(4, layers, 1, lower)
            removed = flags(4, layers, 1, selected)
            count += blocks * (inserted-removed)
        table[selected] = count
    return table


def gamma_vectors(table):
    def beta_complement(omitted):
        kept = tuple(i for i in RANKS if i not in omitted)
        return sum((-1)**(len(kept)-len(s)) * table[s] for s in subsets(kept))
    g0 = beta_complement(())
    g1 = sum(beta_complement((i,)) for i in (1,2,3))
    g2 = beta_complement((1,3))
    h1 = g1 + beta_complement((4,))
    h2 = g2 + beta_complement((1,4)) + beta_complement((2,4))
    return (g0,g1,g2), (g0,h1,h2)


def discriminant(gamma):
    a,b,c = gamma
    if a<=0 or c<=0:
        raise ArithmeticError("extreme coefficients must be positive")
    return b*b-4*a*c


def main():
    if any((x**3+x+3) % Q == 0 for x in range(Q)):
        raise ArithmeticError("the specified cubic is reducible")
    points = LAYERS*Q**5+AUXILIARY
    previous_points = gaussian(8,1)+Q**4
    blocks = AUXILIARY*Q**9
    table = flag_table(LAYERS,AUXILIARY)
    if (points,previous_points,blocks,table[(1,)]) != (
        22721911,436068361,497950493410903,22721911
    ):
        raise ArithmeticError("size certificate")
    gamma,augmented = gamma_vectors(table)
    if (gamma,augmented)!=(EXPECTED_GAMMA,EXPECTED_AUGMENTED):
        raise ArithmeticError("flag or gamma certificate")
    delta,delta_aug = discriminant(gamma),discriminant(augmented)
    if (delta,delta_aug)!=(-179706074395414528249490243868082832924,
                           -1589408575935039670638872072598222554384):
        raise ArithmeticError("discriminant certificate")
    print(f"New witness: {points:,} points; Davis witness: {previous_points:,} points.")
    print(f"Blocks: {blocks:,}.")
    print("gamma",gamma,"discriminant",delta)
    print("augmented gamma",augmented,"discriminant",delta_aug)
    print("real zeros: dual Chow none; dual right augmented -1, multiplicity one")


if __name__=="__main__":
    main()
