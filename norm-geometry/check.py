"""Verify bent-mask spaces by binary polar rank and packings by maximal cliques.

This standard-library checker uses one thread. The polar census takes no cover as input.
It subsequently checks the incidence formulas against the census. All masks are trace coefficients.
"""

from collections import Counter
from itertools import combinations
from math import gcd


def words(rows):
    span = [0]
    for row in rows:
        span += [x ^ row for x in span]
    return span


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            bit = x & -x
            if bit not in pivots:
                pivots[bit] = x
                break
            x ^= pivots[bit]
    return len(pivots)


def polar_flags(p, k):
    n = 2 * p
    q = 1 << p
    size = q * q
    modulus = {3: 67, 5: 1033}[p]
    subfield_modulus = {3: 11, 5: 37}[p]
    powers = []
    x = 1
    for _ in range(size - 1):
        powers.append(x)
        x <<= 1
        if x & size:
            x ^= modulus
    logs = {v: i for i, v in enumerate(powers)}
    assert len(logs) == size - 1 and x == 1

    def power(a, exponent):
        return powers[logs[a] * exponent % (size - 1)] if a else 0

    def mul(a, b):
        return powers[(logs[a] + logs[b]) % (size - 1)] if a and b else 0

    def evaluate(poly, y):
        value = 0
        for j in range(poly.bit_length() - 1, -1, -1):
            value = mul(y, value) ^ ((poly >> j) & 1)
        return value

    def trace(a):
        value = 0
        for j in range(p):
            value ^= power(a, 1 << j)
        assert value in (0, 1)
        return value

    subfield = {0, *powers[::q + 1]}
    u = min(v for v in subfield if evaluate(subfield_modulus, v) == 0)
    basis = [power(u, i) for i in range(p)]
    elements = words(basis)
    assert set(elements) == subfield
    assert {power(u, i) for i in range(q - 1)} == subfield - {0}
    dot = {v: sum(trace(mul(v, z)) << j for j, z in enumerate(basis)) for v in subfield}
    norms = [dot[power(x, q + 1)] for x in range(size)]
    monomials = [power(x, 1 + (1 << k)) for x in range(size)]
    parameters = [g for g in powers if power(g, q + 1) == 1 and power(g, (size - 1) // 3) != 1]
    assert len(parameters) == 2 * (q + 1) // 3
    reference = None
    for g in parameters:
        values = []
        for x in range(size):
            y = mul(g, monomials[x])
            values.append(norms[x] | (dot[y ^ power(y, q)] << p))
        polars = [
            [values[(1 << i) ^ (1 << j)] ^ values[1 << i] ^ values[1 << j] for j in range(n)]
            for i in range(n)
        ]
        # Pack all matrices into integers. Addition of masks becomes XOR.
        single_masks = [
            sum(((polars[i][j] >> b) & 1) << (n * i + j) for i in range(n) for j in range(n))
            for b in range(n)
        ]
        matrices = words(single_masks)
        assert len(set(matrices)) == size
        row_starts = range(0, n * n, n)
        flags = tuple(rank((v >> start) & (size - 1) for start in row_starts) == n for v in matrices)
        if reference is None:
            reference = flags
        assert flags == reference and not flags[0]
    assert sum(reference) == 2 * (size - 1) // 3

    indices = {v: i for i, v in enumerate(elements)}

    def scale(mask):
        a, b = elements[mask % q], elements[mask // q]
        return indices[mul(a, power(u, 2))] | (indices[mul(b, power(u, 1 + (1 << k)))] << p)

    return reference, len(parameters), tuple(scale(i) for i in range(size))


def subspaces(p):
    """Enumerate subspaces of the small p-dimensional coordinate half.

    Each key is a sorted span. Its value lists a basis's binary combinations
    in coefficient order, so extending it doubles a prefix by translation.
    """
    levels = [{(0,): (0,)}]
    for _ in range(p):
        following = {}
        for span, ordered in levels[-1].items():
            todo = set(range(1 << p)).difference(span)
            while todo:
                z = min(todo)
                new = tuple(v ^ z for v in ordered)
                todo.difference_update(new)
                values = ordered + new
                following.setdefault(tuple(sorted(values)), values)
        levels.append(following)
    return levels


def census(p, flags):
    q = 1 << p
    levels = subspaces(p)
    spaces = set()
    # Given the lower intersection D and the higher image U, enumerate maps
    # from U to low/D. A complement of D represents the quotient linearly.
    for dimension, lower in enumerate(levels):
        for intersection in lower:
            if any(not flags[x] for x in intersection if x):
                continue
            complement = []
            covered = set(intersection)
            for i in range(p):
                z = 1 << i
                if z not in covered:
                    complement.append(z)
                    covered.update(tuple(t ^ z for t in covered))
            representatives = words(complement)
            quotient_size = len(representatives)
            assert len(covered) == q and quotient_size * len(intersection) == q
            # table[h][u] contains j for which the whole coefficient coset
            # (representatives[j XOR u] + D, h) is allowed.
            table = []
            for h in range(q):
                good = []
                for j, rep in enumerate(representatives):
                    coset = ((h << p) | (rep ^ v) for v in intersection)
                    if all(z == 0 or flags[z] for z in coset):
                        good.append(j)
                table.append([sum(1 << (j ^ u) for j in good) for u in range(quotient_size)])
            for domain in levels[p - dimension].values():
                def extend(images):
                    count = len(images)
                    if count == len(domain):
                        points = tuple(sorted(
                            (h << p) | (representatives[j] ^ v)
                            for h, j in zip(domain, images) for v in intersection
                        ))
                        assert len(points) == len(set(points)) == q and all(flags[x] for x in points[1:])
                        assert points not in spaces
                        spaces.add(points)
                        return
                    choices = (1 << quotient_size) - 1
                    for i, j in enumerate(images):
                        choices &= table[domain[count + i]][j]
                        if not choices:
                            return
                    while choices:
                        bit = choices & -choices
                        choices ^= bit
                        value = bit.bit_length() - 1
                        extend(images + [v ^ value for v in images])

                extend([0])
    return sorted(spaces)


def packings(p, spaces, scale):
    # For a sorted binary subspace, the entries at powers of two form a basis.
    bases = [tuple(s[1 << i] for i in range(p)) for s in spaces]
    assert all(tuple(sorted(words(basis))) == s for basis, s in zip(bases, spaces))
    edges = [0] * len(bases)
    for i, j in combinations(range(len(bases)), 2):
        if rank(bases[i] + bases[j]) == 2 * p:
            edges[i] |= 1 << j
            edges[j] |= 1 << i

    maximal = []

    def visit(chosen, possible, excluded):
        if not possible:
            if not excluded:
                maximal.append(tuple(sorted(chosen)))
            return
        # Bron–Kerbosch pivoting. A maximal extension must use a vertex
        # outside the pivot's open neighborhood, possibly the pivot itself.
        candidates = possible | excluded
        best = -1
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            i = bit.bit_length() - 1
            degree = (possible & edges[i]).bit_count()
            if degree > best:
                best = degree
                pivot = i
        branch = possible & ~edges[pivot]
        while branch:
            bit = branch & -branch
            branch ^= bit
            i = bit.bit_length() - 1
            visit(chosen + (i,), possible & edges[i], excluded & edges[i])
            possible ^= bit
            excluded |= bit

    vertices = (1 << len(spaces)) - 1
    visit((), vertices, 0)
    assert len(set(maximal)) == len(maximal)
    histogram = Counter(map(len, maximal))
    all_packs = set()
    for clique in maximal:
        common_neighbors = vertices
        for i in clique:
            common_neighbors &= edges[i]
        assert not common_neighbors
        assert all(edges[i] & (1 << j) for i, j in combinations(clique, 2))
        for j in range(len(clique) + 1):
            all_packs.update(combinations(clique, j))
    counts = Counter(map(len, all_packs))
    assert counts[max(counts)] == histogram[max(histogram)]

    ids = {s: i for i, s in enumerate(spaces)}
    permutation = [ids[tuple(sorted(scale[x] for x in s))] for s in spaces]
    fixed = {spaces[i] for i, j in enumerate(permutation) if i == j}
    q = 1 << p
    assert fixed == {tuple(range(q)), tuple(j << p for j in range(q))}
    remaining = {s for s in maximal if len(s) == max(histogram)}
    orbit_sizes = Counter()
    while remaining:
        s = first = next(iter(remaining))
        length = 0
        while s in remaining:
            remaining.remove(s)
            length += 1
            s = tuple(sorted(permutation[i] for i in s))
        assert s == first and (q - 1) % length == 0
        orbit_sizes[length] += 1
    return dict(sorted(counts.items())), dict(sorted(histogram.items())), dict(sorted(orbit_sizes.items()))




def audit(p,k,mod):
    q=1<<p
    def mul(x,y):
        v=0
        while y:
            if y&1:v^=x
            x*=2
            y>>=1
            if x>=q:x^=mod
        return v
    M=[[mul(x,y) for x in range(q)] for y in range(q)]
    assert all(len(set(r))==q for r in M[1:])
    inv=[0]+[M[x].index(1) for x in range(1,q)]
    sq=[M[x][x] for x in range(q)]
    root=[sq.index(x) for x in range(q)]
    def frob(i,x):
        for _ in range(i%p):x=sq[x]
        return x
    def trace(x):
        y=0
        for _ in range(p):
            y^=x
            x=sq[x]
        assert y<2
        return y
    tr=list(map(trace,range(q)))
    s=[frob(k,x) for x in range(q)]
    t=[frob(-k,x) for x in range(q)]
    # Construct R1,J1 directly from the defining two equations.
    r1=[]
    j1=[]
    for a in range(q):
        for b in range(q):
            if a^b^t[b]!=root[a] or not (a|b):continue
            if not tr[a]:r1.append((a,b))
            if not tr[b]:j1.append((a,b))
    assert len(j1)==len(r1)==q-1
    assert len(set(j1)&set(r1))==q//2-1
    def build(base):
        members={0:frozenset(range(q,q*q,q))}
        for c in range(1,q):
            u,v=inv[sq[c]],inv[M[c][s[c]]]
            masks=frozenset(M[a][u]+q*M[b][v] for a,b in base)
            assert len(masks)==q-1
            members[c]=masks
        return members
    R,J=build(r1),build(j1)
    D={0:frozenset(range(1,q))}
    for y in range(1,q):
        u=M[s[y]][inv[y]]
        v=inv[u]
        D[y]=frozenset((M[b][u]^t[M[b][v]])+q*b for b in range(1,q))
    def index(U):
        idx={}
        for c,words in U.items():
            for x in words:idx.setdefault(x,[]).append(c)
        return idx
    di,ji,ri=map(index,(D,J,R))
    assert len(set(D.values())|set(J.values())|set(R.values()))==3*q-1
    assert set(di)==set(ji) and len(di)==2*(q*q-1)//3
    assert set(ri)=={x for x,v in di.items() if x>=q and len(v)==1}
    pairs=set()
    lines=set()
    for x,labels in di.items():
        assert len(labels)==len(ji[x]) in (1,3)
        if x in ri:
            assert len(ri[x])==2
            c,d=ri[x]
            assert labels==[c^d] and (c,d) not in pairs
            pairs.add((c,d))
        if len(labels)==3:
            a,b,c=labels
            assert a^b==c
            pts={root[M[y][z]] for y,z in combinations(labels,2)}
            assert pts==set(ji[x])
            u,v,w=sorted(inv[c] for c in pts)
            assert u^v==w
            for pair in combinations(sorted(pts),2):
                assert pair not in lines
                lines.add(pair)
    assert len(pairs)==q*(q-1)//2
    assert len(lines)==(q-1)*(q-2)//2
    print("p",p,"k",k,"spaces",3*q-1,"pairs",len(pairs),"lines",len(lines)//3,
          "bent masks",len(di),flush=True)
    return set(D.values())|set(J.values())|set(R.values())


def main():
    for p, k in [(3, 1), (3, 5), (5, 1), (5, 9), (5, 3), (5, 7)]:
        flags, parameter_count, scale = polar_flags(p, k)
        spaces = census(p, flags)
        constructed = audit(p,k,{3:11,5:37}[p])
        assert constructed <= {frozenset(v[1:]) for v in spaces}
        degrees = Counter(x for s in spaces for x in s[1:])
        assert set(degrees) == {i for i, bent in enumerate(flags) if bent}
        all_packs, maximal, orbits = packings(p, spaces, scale)
        if p == 3:
            expected = [1, 44, 260, 224]
            assert maximal == {2: 22, 3: 224} and orbits == {7: 32}
        elif k in (1, 9):
            expected = [1, 188, 3194, 5270, 3565, 310]
            assert maximal == {2: 993, 3: 310, 4: 2325, 5: 310} and orbits == {31: 10}
        else:
            expected = [1, 157, 1830]
            assert maximal == {2: 1830} and orbits == {1: 1, 31: 59}
        assert all_packs == dict(enumerate(expected))
        print(f'p={p} k={k} norm-one noncubes={parameter_count} bent={sum(flags)} spaces={len(spaces)}')
        print('point degrees', dict(sorted(Counter(degrees.values()).items())))
        print('all packings', all_packs, 'maximal packings', maximal, 'maximum-pack orbit lengths', orbits)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()
    for p,mod in ((7,131),(9,529)):
        for k in range(1,2*p,2):
            if gcd(k,p)==1:audit(p,k,mod)
