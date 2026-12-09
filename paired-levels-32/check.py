"""Exact refinement profile for four-level factors on 32 runs, using only Python."""
from collections import Counter
from functools import cache, reduce
from itertools import combinations, permutations
from operator import and_, or_


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


ROWS = tuple(range(32))
ORDERS = tuple(permutations(range(4)))


def reduced_code(table):
    # Flip rows and columns to clear the first row and column.
    return tuple(tuple(table[a][b] ^ table[0][b] ^ table[a][0] ^ table[0][0]
                       for b in range(4)) for a in range(4))


def sign_classes():
    reached = set()
    for number in range(512):
        e = tuple(map(int, f"{number:09b}"))
        seed = tuple(tuple(0 if not a or not b else e[3*(a-1)+b-1]
                           for b in range(4)) for a in range(4))
        if seed in reached:
            continue
        orbit = {seed}
        stack = [seed]
        while stack:
            s = stack.pop()
            moves = [tuple(zip(*s))]
            for i in range(3):
                t = list(s)
                t[i], t[i+1] = t[i+1], t[i]
                moves.append(tuple(t))
            for t in moves:
                v = reduced_code(t)
                if v not in orbit:
                    orbit.add(v)
                    stack.append(v)
        require(orbit.isdisjoint(reached), "overlapping sign orbits")
        reached.update(orbit)
        yield seed, len(orbit)
    require(len(reached) == 512, "missing sign patterns")


def columns(signs):
    # Rows are (first coarse a, first bit t, second coarse b), in that order.
    # Enumerate the four colors on each of the eight left stars directly.
    blocked = [0]*8
    cells = [0]*4
    def visit(left):
        if left == 8:
            yield tuple(cells)
            return
        a, bit = divmod(left, 2)
        destinations = [2*b + (bit ^ signs[a][b]) for b in range(4)]
        for order in (ORDERS if left else (ORDERS[0],)):
            marks = tuple(1 << x for x in order)
            if any(blocked[d] & v for d,v in zip(destinations, marks)):
                continue
            for b, (d, v) in enumerate(zip(destinations, marks)):
                blocked[d] ^= v
                cells[order[b]] ^= 1 << (4*left+b)
            yield from visit(left+1)
            for b, (d, v) in enumerate(zip(destinations, marks)):
                blocked[d] ^= v
                cells[order[b]] ^= 1 << (4*left+b)
    yield from visit(0)


def balanced_neighbors(cols):
    # All memberships fit in Python integers, one bit per normalized column.
    contains = {}
    for i, col in enumerate(cols):
        for cell in col:
            contains[cell] = contains.get(cell,0) | (1 << i)
    valid = {}
    for a in contains:
        bad = 0
        for b, containing_b in contains.items():
            if (a & b).bit_count() != 2:
                bad |= containing_b
        valid[a] = ~bad
    return [valid[a] & valid[b] & valid[c] & valid[d] & ((1 << len(cols)) - (2 << i))
            for i, (a,b,c,d) in enumerate(cols)]


def set_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def quadruples(adj):
    for i, right in enumerate(adj):
        for j in set_indices(right):
            common = right & adj[j]
            for k in set_indices(common):
                for l in set_indices(common & adj[k]):
                    yield i,j,k,l


def triangle_data(cols):
    # For all row triples (x,y,z), record equality on each of the three edges
    # and equality on the whole triple. A bit position represents one row triple.
    triples = list(combinations(ROWS,3))
    lookup = {}
    for cell in {x for col in cols for x in col}:
        bits = [0]*4
        for t, (x,y,z) in enumerate(triples):
            dx,dy,dz = (cell >> x) & 1, (cell >> y) & 1, (cell >> z) & 1
            eq = (dx & dy, dx & dz, dy & dz, dx & dy & dz)
            for k in range(4):
                if eq[k]: bits[k] |= 1 << t
        lookup[cell] = bits
    return [tuple(reduce(or_, row) for row in zip(*(lookup[g] for g in col))) for col in cols]


def twice_on_all_three_edges(data):
    once = [0]*3
    twice = [0]*3
    for edges in data:
        for i in range(3):
            twice[i] |= once[i] & edges[i]
            once[i] |= edges[i]
    return twice[0] & twice[1] & twice[2]


@cache
def halves(cell):
    # Exactly one side of each unordered 4+4 split contains the least row.
    first, *rest = set_indices(cell)
    return [(1 << first) | sum(1 << r for r in tail) for tail in combinations(rest, 3)]


@cache
def valid_halves(cell, other):
    # A half is legal against other iff it contains each of its four levels once.
    return sum(1 << i for i, half in enumerate(halves(cell))
               if all((half & level).bit_count() == 1 for level in other))


def can_refine(cell_column, other_columns):
    for cell in cell_column:
        mask = (1 << 35) - 1
        for other in other_columns:
            mask &= valid_halves(cell, other)
            if mask == 0:
                return False
    return True


def check_four_refinements():
    # Bits a,...,e in GF(2) range independently. Coarse values are encoded lo+2*hi.
    # Only columns 0,1,4,5 are refined. The three remaining columns stay coarse.
    refined = (0, 1, 4, 5)
    coarse = [[] for _ in range(7)]
    full = {i: [] for i in refined}
    for r in range(32):
        a, b, c, d, e = ((r >> k) & 1 for k in range(5))
        digits = ((d, e), (a, b), (a^c^e, b^d^e), (a^c^d^e, b^c^e),
                  (a^d^e, b^d), (a^d, b^e), (b^c^d, a^e))
        fine = {0: 1^c, 1: 1^c, 4: 1^c^e, 5: 1^c^d}
        for i, (lo, hi) in enumerate(digits):
            value = lo + 2*hi
            coarse[i].append(value)
            if i in fine:
                full[i].append(2*value + fine[i])
    for width in (6, 7):
        grids = check_mixed_witness(coarse[:width], full)
        print(f"{width} coarse factors, four refined: {grids} ordered grids, "
              f"{32*grids} singleton cells")


def check_mixed_witness(coarse, full):
    width = len(coarse)
    for i, j in combinations(range(width), 2):
        counts = Counter(zip(coarse[i], coarse[j]))
        require(len(counts) == 16 and set(counts.values()) == {2}, "coarse witness grid")
    grids = 0
    for i, column in full.items():
        require(set(column) == set(range(8)), "invalid fine levels")
        require([symbol//2 for symbol in column] == coarse[i], "wrong coarse pairs")
        for j in range(width):
            if i != j:
                require(len(set(zip(column, coarse[j]))) == 32, "refined witness grid")
                grids += 1
    return grids


def check_morgan_uddin():
    """Check the seven columns displayed in Morgan and Uddin (1996), Table 3."""
    # First row of each Latin square in their two layers. The next three rows
    # add 3, 2 and 1, respectively, by binary field addition on the labels.
    first_rows = (("3012", "1230"), ("3120", "0213"), ("3201", "2310"),
                  ("3021", "3021"), ("3102", "3102"))
    rows = []
    for layer in range(2):
        for i, shift in enumerate((0, 3, 2, 1)):
            for j in range(4):
                treatments = [int(pair[layer][j]) ^ shift for pair in first_rows]
                rows.append((i, j, *treatments))
    coarse = list(zip(*rows))
    check_mixed_witness(coarse, {})
    columns = [tuple(sum(1 << r for r in ROWS if col[r] == level)
                     for level in range(4)) for col in coarse]
    refinable = [i for i, col in enumerate(columns)
                 if can_refine(col, columns[:i] + columns[i+1:])]
    require(refinable == [0, 1], "unexpected refinements of Morgan and Uddin's Table 3")
    print("morgan and uddin table 3: 7 coarse factors, 2 refinable")


def check_nine():
    # Dual space GF(8) x GF(2)^2. For each t, two slopes are t and xt,
    # calculated using x³ = x + 1 over the binary field.
    coarse = [[] for _ in range(9)]
    full = []
    for r in range(32):
        full.append(r & 7)
        coarse[0].append((r & 7)//2)
        for t in range(8):
            xt = (t << 1) ^ (0b1011 if t & 4 else 0)
            lo = ((r & (8 | t)).bit_count()) % 2
            hi = ((r & (16 | xt)).bit_count()) % 2
            coarse[t+1].append(lo + 2*hi)
    grids = check_mixed_witness(coarse, {0: full})
    print(f"nine coarse factors, one refined: {grids} ordered grids, {32*grids} singleton cells")


def check_five():
    """An affine plane over GF(4), with two copies identified by the fine bit."""
    # Basis 1, x with x² = x + 1. Addition of field elements is bitwise XOR.
    mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    rows = []
    for x in range(4):
        for y in range(4):
            for bit in range(2):
                coarse = [x] + [y ^ mul[slope][x] for slope in range(4)]
                rows.append(tuple(2 * a + bit for a in coarse))
    grids = cells = 0
    for i, j in permutations(range(5), 2):
        values = {(row[i], row[j] // 2) for row in rows}
        target = {(full, coarse) for full in range(8) for coarse in range(4)}
        require(values == target and len(rows) == 32, "unbalanced five-factor witness")
        grids += 1
        cells += len(values)
    print(f"five factors: {grids} ordered grids, {cells} singleton cells")


def search():
    first = tuple(sum(1 << r for r in ROWS if r//8 == a) for a in range(4))
    second = tuple(sum(1 << r for r in ROWS if r%4 == b) for b in range(4))
    all_counts = []
    histogram = Counter()
    width_seven = Counter()
    for signs, size in sign_classes():
        cols = list(columns(signs))
        require(len(set(cols)) == len(cols), "duplicate coloring")
        adj = balanced_neighbors(cols)
        cases = list(quadruples(adj))
        triangles = 0
        counts = Counter()
        if cases:
            data = triangle_data([first, second, *cols])
            for c in cases:
                selected = [*data[:2], *(data[i+2] for i in c)]
                double_edges = twice_on_all_three_edges(selected)
                bad = [bool(double_edges & features[3]) for features in selected]
                require(any(bad), f"quartet {c} survives the triangle test")
                require(not bad[0] and not bad[1], "a fixed anchor has a forbidden triangle")
                triangles += 1
                factors = [first, second, *(cols[i] for i in c)]
                refinable = 2
                for i in range(2, 6):
                    if not bad[i] and can_refine(factors[i], factors[:i] + factors[i+1:]):
                        refinable += 1
                counts[refinable] += 1
                # All entries in adj[j] are strictly larger than j. The common
                # neighbors therefore extend the quartet once per five-clique.
                common = reduce(and_, (adj[j] for j in c))
                for z in set_indices(common):
                    require(not (common & adj[z]), "six additional coarse factors")
                    seven = [*factors, cols[z]]
                    good = sum(can_refine(seven[i], seven[:i]+seven[i+1:])
                               for i in range(2, 7) if i == 6 or not bad[i])
                    width_seven[2+good] += 1
        halves.cache_clear()
        valid_halves.cache_clear()
        histogram.update(counts)
        code = ''.join(str(v) for row in signs for v in row)
        print(f"{code} orbit={size} colors={len(cols)} "
              f"balanced={len(cases)} triangle={triangles} refinable_widths={dict(sorted(counts.items()))}",flush=True)
        all_counts.append((len(cols), len(cases), triangles))
    return tuple(map(sum,zip(*all_counts))), histogram, width_seven


if __name__ == "__main__":
    check_five()
    check_four_refinements()
    check_nine()
    check_morgan_uddin()
    (colorings, quartets, triangles), histogram, width_seven = search()
    require((colorings, quartets, triangles) == (32456, 148646, 148646),
            "independent enumeration totals differ")
    print(f"{colorings} normalized colorings, {quartets} balanced quartets, "
          f"{triangles} quartets rejected by a triangle")
    require(histogram == {2: 146352, 3: 2240, 4: 54}, "refinable-width distribution differs")
    print(f"six-column coarse refinable widths = {dict(sorted(histogram.items()))}")
    print("maximum refined factors among six coarse factors = 4")
    print("maximum factors when every factor is refined = 5")
    require(width_seven == {2: 27090, 3: 540, 4: 18}, "seven-column distribution differs")
    print(f"seven-column coarse refinable widths = {dict(sorted(width_seven.items()))}")
    print("maximum coarse factors admitting two refinements = 7")
    print("coarse widths 2 to 9: maximum refined widths = 2, 3, 4, 5, 4, 4, 1, 1")
