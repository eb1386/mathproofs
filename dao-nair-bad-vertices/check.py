"""Exact small controls for Đào and Nair's good-vertex question, over F_2."""
from collections import defaultdict
from itertools import combinations


def subsets(mask):
    subset = mask
    yield subset
    while subset:
        subset = (subset - 1) & mask
        yield subset


def atoms(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def require(value, description):
    if not value:
        raise ArithmeticError(description)


def bad_vertices(generators):
    support = 0
    for g in generators:
        support |= g
    bad = 0
    for x in atoms(support):
        for g in generators:
            if not (x & g) and all(((g ^ y) | x) not in generators for y in atoms(g)):
                bad |= x
                break
    return bad


def boundary_rank(faces, smaller):
    indices = {face: i for i, face in enumerate(smaller)}
    pivots = {}
    for face in faces:
        column = sum(1 << indices[face ^ x] for x in atoms(face))
        while column:
            lead = column.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = column
                break
            column ^= pivots[lead]
    return len(pivots)


def quotient_regularity(vertices, generators):
    faces = [f for f in subsets(vertices) if not any(f & g == g for g in generators)]
    maximum = 0
    for w in subsets(vertices):
        levels = defaultdict(list)
        for f in faces:
            if f & w == f:
                levels[f.bit_count()].append(f)
        top = max(levels)
        if top <= maximum:
            continue
        next_rank = 0
        for k in range(top, maximum, -1):
            rank = boundary_rank(levels[k], levels[k - 1])
            if len(levels[k]) > rank + next_rank:
                maximum = k
                break
            next_rank = rank
    return maximum


def matching(m):
    return {3 << (2*i) for i in range(m)}


def main():
    count = 0
    require(len(set(subsets(0b101101))) == 16, "enumerate every subset")
    require(quotient_regularity(15, matching(2)) == 2, "two disjoint edges")
    for n in range(1, 6):
        vertices = (1 << n) - 1
        possible = [a | b for a,b in combinations(atoms(vertices), 2)]
        for chosen in range(1, 1 << len(possible)):
            edges = {e for i,e in enumerate(possible) if chosen & (1 << i)}
            bad = bad_vertices(edges)
            core = {e for e in edges if e & bad == e}
            r = quotient_regularity(vertices, edges)
            require(r == max(1, quotient_regularity(bad, core)), "graph core")
            require(r <= max(1, bad.bit_count()//2), "graph bound")
            count += 1
    print(f"{count} nonempty labeled graphs on up to 5 vertices pass the core identity.")
    for t in range(4, 10):
        vertices = (1 << t) - 1
        for r in range(2, t//2 + 1):
            edges = matching(r)
            edges.update(1 | (1 << j) for j in range(2*r, t))
            require(bad_vertices(edges) == vertices, "exact bad count")
            require(quotient_regularity(vertices, edges) == r, "attained quotient regularity")
        n = t + 2
        path_complement = {(1<<a)|(1<<b) for a,b in combinations(range(n),2) if b != a+1}
        require(bad_vertices(path_complement).bit_count() == t, "path complement bad vertices")
        require(quotient_regularity((1<<n)-1,path_complement) == 1, "linear path complement")
    print("every allowed graph regularity is attained at each bad-vertex count from 4 through 9.")
    for d,m in ((3,3),(3,4),(3,5),(4,4),(4,5),(5,5)):
        vertices = (1<<(2*m))-1
        edges = matching(m)
        gens = {w for w in subsets(vertices) if w.bit_count() == d and any(w&e == e for e in edges)}
        require(bad_vertices(gens) == 0, "all variables are good")
        reg = quotient_regularity(vertices,gens) + 1
        require(reg == m+1, "squarefree ideal regularity")
        print(f"degree {d}, {2*m} variables, {len(gens)} generators, 0 bad vertices, regularity {reg}.")
    for d,m,t in ((3,3,1),(3,4,2),(4,4,2)):
        old = (1 << (2*m)) - 1
        new = ((1 << t)-1) << (2*m)
        gen = {w for w in subsets(old) if w.bit_count()==d and any(w&e==e for e in matching(m))}
        partial = [w for w in subsets(old) if w.bit_count()==d-1 and w&3==3]
        gen.update(w|z for w in partial for z in atoms(new))
        require(bad_vertices(gen)==new, "prescribed supported bad vertices")
        require(quotient_regularity(old|new,gen) == m, "exact marked regularity")
    for d,t in ((3,0),(3,1),(3,3),(4,2)):
        n = t + 3
        common = ((1 << (d-2))-1) << n
        gen = {common|(1<<a)|(1<<b) for a,b in combinations(range(n),2)
               if b==n-1 or b!=a+1}
        require(bad_vertices(gen).bit_count()==t,"linear endpoint bad vertices")
        require(quotient_regularity(((1<<n)-1)|common,gen)+1==d,"linear endpoint regularity")
    print("three marked ideals and four linear endpoint ideals attain their exact predictions.")


if __name__ == "__main__":
    main()
