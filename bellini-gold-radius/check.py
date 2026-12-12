"""Exact radius-three search using derivatives of two Gold powers and joins of lines.

No Hermitian minimum-rank bound, no lifting preimages and no seed table files.
"""

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations


def field():
    exp = [1]
    for _ in range(1022):
        x = exp[-1] * 2
        exp.append(x ^ (1033 if x & 1024 else 0))
    assert set(exp) == set(range(1, 1024)) and exp[-1] * 2 ^ 1033 == 1
    return exp


def orbit_list(exp):
    logs = {x: i for i, x in enumerate(exp)}
    # Use every independent pair modulo a fixed anchor, deduplicating the
    # resulting spaces by their unordered nonzero elements. Each plane has
    # 3 unordered bases over the binary field.
    raw = set()
    for u in (1, 2, 4):
        family = Counter()
        for v, w in combinations([j for j in range(1, 1024) if not j & u], 2):
            family[tuple(sorted((u, v, w, u^v, u^w, v^w, u^v^w)))] += 1
        assert set(family.values()) == {3} and len(family) == 43435
        raw.update(family)
    cases = []
    while raw:
        current = raw.pop()
        seen = set()
        for j in range(10):
            powers = [logs[x]*(1 << j) for x in current]
            for anchor in powers:
                scaled = tuple(sorted(exp[(x - 3*(anchor//3)) % 1023] for x in powers))
                seen.add(scaled)
        assert current in seen
        for x in seen - {current}:
            raw.remove(x)
        mass = sum(sum(u in x for u in (1, 2, 4)) for x in seen) * 341
        assert mass % 7 == 0
        cases.append((min(seen), mass//7))
    assert Counter(v for _, v in cases) == {3410: 1849, 1705: 25}
    assert sum(w for _, w in cases) == 6347715
    return sorted(cases)


def dots(basis):
    plane = [0]
    for e in basis:
        plane += [z ^ e for z in plane]
    return plane


def init(exponent):
    global derivatives, planes, fieldmask, cube, trace_masks
    assert exponent in (3,9)
    cube = exponent == 3
    exp = field()
    # x^33 has 5-dimensional binary image. Index that subfield by
    # the basis 1, g^33, g^66, g^99, g^132.
    sub = {x: i for i, x in enumerate(dots([exp[33*i] for i in range(5)]))}
    assert len(sub) == 32
    f, extra = [0]*1024, [0]*1024
    for i, x in enumerate(exp):
        f[x] = exp[(exponent*i) % 1023]
        extra[x] = exp[((12-exponent)*i) % 1023] | (sub[exp[(33*i) % 1023]] << 10)
    # Check independence of all 25 coordinate functions after polarization.
    piv = {}
    for i, j in combinations((1 << h for h in range(10)), 2):
        v = (f[i] ^ f[j] ^ f[i^j]) | ((extra[i] ^ extra[j] ^ extra[i^j]) << 10)
        while v:
            low = v & -v
            if low not in piv:
                piv[low] = v
                break
            v ^= piv[low]
    assert len(piv) == 25
    trace_masks = {}
    if cube:
        absolute = []
        for j in range(1023):
            trace = 0
            for i in range(10):
                trace ^= exp[(j << i) % 1023]
            assert trace in (0, 1)
            absolute.append(trace)
        for j, v in enumerate(exp):
            mask = sum(absolute[(h-3*j) % 1023] << h for h in range(10))
            assert mask > 0
            trace_masks[v] = mask

    derivatives = []
    for p in exp[:341]:
        row = {}
        for y in range(1024):
            q = f[p^y] ^ f[p] ^ f[y]
            h = extra[p^y] ^ extra[p] ^ extra[y]
            assert row.setdefault(q, h) == h
        assert len(row) == 512 and row[0] == 0
        derivatives.append(row)
    fieldmask = (1 << (1 << 18)) - 1
    planes = [fieldmask // ((1 << (1 << j)) + 1) << (1 << j) for j in range(18)]
    assert all(p.bit_count() == 1 << 17 for p in planes)


def xor(basis, mask):
    result = 0
    while mask:
        bit = mask & -mask
        result ^= basis[bit.bit_length()-1]
        mask -= bit
    return result


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits -= bit


def verify(case):
    A, weight = case
    a, b = A[:2]
    c = next(v for v in A if v > b and v != a ^ b)
    vectors = dots([a, b, c])
    assert sorted(vectors)[1:] == list(A)
    # A quotient vector has 3 bits for its restriction to A and 15 for
    # the complementary Gold and norm coordinates. For each direction,
    # require the three new forms to separate the nonzero q in A
    # that occur as polar derivatives of the chosen Gold map.
    safe = fieldmask ^ 1
    open_pairs = []
    for row in derivatives:
        cov = [j | (row[vectors[j]] << 3) for j in range(1, 8) if vectors[j] in row]
        if len(cov) == 7:
            # Restriction must have full rank three on a completion.
            safe &= xor(planes, cov[0]) | xor(planes, cov[1]) | xor(planes, cov[3])
        else:
            assert len(cov) == 3 and cov[0] ^ cov[1] == cov[2]
            open_pairs.append(cov[:2])
    size = 1 << 18
    good = [8*i+j for i, b0 in enumerate(safe.to_bytes(size//8, 'little')) for j in indices(b0)]
    assert good[:7] == list(range(1, 8))
    # Intersect allowable partners as bit sets, keeping all vectors even
    # if the corresponding matrix has a large radical.
    full = (1 << len(good))-1
    compact = [int(''.join('1' if z >> j & 1 else '0' for z in reversed(good)), 2)
               for j in range(18)]
    avoid = [xor(compact,u) | xor(compact,v) for u,v in open_pairs]
    # Transpose the two character tests for fast evaluation of each z.
    low, high = [], []
    for t in range(2):
        masks = [sum(((pair[t] >> i) & 1) << j for j, pair in enumerate(open_pairs))
                 for i in range(18)]
        low.append(dots(masks[:9]))
        high.append(dots(masks[9:]))
    universe = (1 << len(open_pairs))-1
    kills = {z: universe ^ ((low[0][z%512] ^ high[0][z//512]) |
                            (low[1][z%512] ^ high[1][z//512])) for z in good}
    pencil = defaultdict(list)
    lines = 0
    for i, u in enumerate(good):
        possible = full ^ ((1 << (i+1))-1)
        for h in indices(kills[u]):
            possible &= avoid[h]
            if not possible:
                break
        for j in indices(possible):
            v = good[j]
            w = u ^ v
            if v >= w or w not in kills:
                continue
            assert not kills[u] & kills[v]
            line = frozenset((u, v, w))
            for x in line:
                pencil[x].append(line)
            lines += 1
    spaces = set()
    for p, through in pencil.items():
        for j, k in combinations(through, 2):
            other = next(x for x in k if x != p)
            points = j | k | {other ^ x for x in j}
            assert len(points) == 7
            if not points <= kills.keys():
                continue
            if any(kills[x] & kills[y] for x,y in combinations(points,2)):
                continue
            assert sum(kills[x] for x in points) == universe
            spaces.add(points)
    distances = sorted(sum(x < 8 for x in s) for s in spaces)
    assert distances == ([3]*7+[7] if cube else [7]), (case, distances)
    expected = {frozenset(range(1,8))}
    if cube:
        # Restriction of l to A is the low three bits z.
        # Add l(v) Tr(v^(-3) x^9) to the coordinate l(x^3).
        for j in range(1,8):
            t = trace_masks[vectors[j]] << 3
            expected.add(frozenset(z | (t if (j & z).bit_count() % 2 else 0)
                                   for z in range(1,8)))
    assert spaces == expected
    return weight, lines, len(good)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    cases = orbit_list(field())
    print("normalized orbits", len(cases), flush=True)
    assert 25*1705 + 1849*3410 == 6347715
    print("short orbits = 25, full orbits = 1849")
    for exponent in (3,9):
        total = 0
        histogram = Counter()
        with ProcessPoolExecutor(3, initializer=init, initargs=(exponent,)) as pool:
            for weight, lines, safe in pool.map(verify, cases, chunksize=3):
                total += weight
                histogram[lines] += 1
        assert total == 6347715
        print(f"Gold power = {exponent}, seeds = {total}, "
              f"eligible lines per representative = {min(histogram)}..{max(histogram)}",flush=True)
        # Each distance-one space contains [9 choose 7]_2 seeds.
        multiplicity = (511*255)//(3*1)
        neighbours, rem = divmod(total * (7 if exponent == 3 else 0), multiplicity)
        assert rem == 0 and neighbours == (1023 if exponent == 3 else 0)
        print(f"distance 1 = {neighbours}, distance 2 = 0, distance 3 = 0", flush=True)
