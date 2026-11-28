"""Exact finite checks of the coloring schedule, grids, and puncture sampling."""

from collections import deque


PALETTE = ((1, 2), (3, 2), (3, 1), (2, 1), (2, 3), (1, 3))


def state(point, radius, unit):
    # All points are half-units, and all thresholds are multiples of a unit.
    k, f = divmod(point, 2 * unit)
    if f < 2 * radius:
        return 3 * k + 2
    if f < 2 * (unit - radius):
        return 3 * k + 3
    return 3 * k + 4


def verify(unit):
    radii = range(1, unit // 3 + 1)
    edges = 0
    for s in radii:
        for p in (0, 1):
            rare = 0
            for x in range(1, 4 * unit, 2):
                i = state(x, s, unit)
                rare += PALETTE[i % 6][p] == 3
                shifted = state(x + 2 * unit, s, unit)
                assert PALETTE[shifted % 6][1-p] == PALETTE[i % 6][p]
                for t in radii:
                    gap = min(s, t)
                    for delta in range(-gap, gap + 1):
                        j = state(x + 2 * delta, t, unit)
                        assert abs(i-j) <= 1
                        assert PALETTE[i % 6][p] != PALETTE[j % 6][1-p]
                        edges += 1
            assert rare == 2 * s
    return edges


def verify_klein(r, s):
    def coloring(i, j):
        mark = i % 2
        if j == mark:
            return 4 if i == 0 else 3
        representative = mark + (j - mark) % r
        return 1 + (i + representative) % 2

    edges = set()
    colors = {}
    for i in range(s):
        for j in range(r):
            u = (i,j)
            colors[u] = coloring(i,j)
            across = (i+1,j) if i+1 < s else (0,(-j) % r)
            edges.add(frozenset((u,across)))
            edges.add(frozenset((u,(i,(j+1) % r))))
    assert len(edges) == 2*r*s
    assert all(len({colors[u] for u in edge}) == 2 for edge in edges)
    assert sum(c == 3 for c in colors.values()) == s-1
    assert sum(c == 4 for c in colors.values()) == 1
    # The independent lower certificate is a collection of disjoint odd cycles.
    columns = [tuple((i,j) for j in range(r)) for i in range(s)]
    assert len({u for column in columns for u in column}) == s*r
    for column in columns:
        assert len(column) % 2 == 1
        assert all(frozenset((a,b)) in edges
                   for a,b in zip(column, column[1:] + column[:1]))
    band_counts = dict.fromkeys(colors, 0)
    for i in range(s):
        opposite = lambda j: (i+1,j) if i+1 < s else (0,(-j) % r)
        squares = [frozenset(((i,j),(i,(j+1) % r),opposite(j),opposite((j+1) % r)))
                   for j in range(r)]
        for left,right in zip(squares, squares[1:] + squares[:1]):
            assert len(left) == 4 and left & right in edges
        band = set.union(*(set(square) for square in squares))
        assert band.issuperset(columns[i])
        for u in band:
            band_counts[u] += 1
    assert set(band_counts.values()) == {2}
    neighbors = {u: set() for u in colors}
    for edge in edges:
        a,b = edge
        neighbors[a].add(b)
        neighbors[b].add(a)
    rare = {u for u in colors if colors[u] >= 3}
    safe = [u for u in colors if u not in rare and neighbors[u].isdisjoint(rare)]
    options = max(([u for u in safe if colors[u] == c] for c in (1,2)), key=len)
    for total, u in enumerate(options, start=s):
        colors[u] = 3
        assert all(colors[v] != 3 for v in neighbors[u])
        assert sum(c == 3 for c in colors.values()) == total
    return len(options)


def verify_puncture_sampling(r):
    # On the reflected square grid, choose a vertical systole at column zero.
    columns = r + 2
    root = (0,0)
    distance = {root: 0}
    queue = deque([root])
    while queue:
        i,j = u = queue.popleft()
        left = (i-1,j) if i else (columns-1,(-j) % r)
        right = (i+1,j) if i+1 < columns else (0,(-j) % r)
        for v in (left,right,(i,(j+1) % r),(i,(j-1) % r)):
            if v not in distance:
                distance[v] = distance[u] + 1
                queue.append(v)
    layers = range((r+99)//100, r//50 + 1)
    radii = range((r+4)//5, r//4 + 1)
    selected = [(i,j-i) for i in layers for j in radii]
    assert len(set(selected)) == len(layers)*len(radii)
    for i in layers:
        # All angular target values occur on a single connected whole column.
        assert set(radii).issubset({distance[i,j] for j in range(r)})
        for j in radii:
            assert distance[i,j-i] == j
    return len(selected)


if __name__ == "__main__":
    count = sum(verify(unit) for unit in (6, 9, 12, 24, 36, 60))
    print(f"proper adjacent-color checks = {count}")
    print("color-three fraction = vertex radius, on all tested grids")
    grids = [(r,s) for r in range(3,26,2) for s in range(r,32,2)]
    adjustments = sum(verify_klein(r,s) for r,s in grids)
    print(f"exact klein bottle grid optima checked = {len(grids)}")
    print(f"additional prescribed class sizes checked = {adjustments}")
    print(f"odd triangulation bands checked = {sum(s for r,s in grids)}")
    samples = sum(verify_puncture_sampling(r) for r in (201,301,401,501))
    print(f"distinct two-coordinate punctures checked = {samples}")
