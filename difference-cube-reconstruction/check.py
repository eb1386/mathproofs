"""Exact small controls for isotopy, paratopy and opposite difference sets."""

from collections import Counter, deque
from itertools import permutations, product


def slice_masks(table):
    n = len(table)
    return [[sum(1 << z for z in range(n) if table[table[x][y]][z] == 0)
             for y in range(n)] for x in range(n)]


def isotopies(source, target):
    # Exhaust all independent relabelings of the three axes.
    n = len(source)
    source, target = slice_masks(source), slice_masks(target)
    perms = list(permutations(range(n)))
    count = 0
    for pz in perms:
        masks = [[sum(1 << pz[z] for z in range(n) if src >> z & 1)
                  for src in row] for row in source]
        for px, py in product(perms, repeat=2):
            if all(masks[x][y] == target[px[x]][py[y]] for x,y in product(range(n), repeat=2)):
                count += 1
    return count


def group27():
    # F_3[t]/(t^3-t-1). Encode a+bt+ct² by a+3b+9c.
    def add(x, y):
        return sum(((x // d + y // d) % 3)*d for d in (1, 3, 9))

    def mul(x, y):
        coeff = [0]*5
        for i, j in product(range(3), repeat=2):
            coeff[i+j] += (x//3**i % 3)*(y//3**j % 3)
        for i in (4, 3):
            coeff[i-2] += coeff[i]
            coeff[i-3] += coeff[i]
        return sum((coeff[i] % 3)*3**i for i in range(3))

    frob = [mul(mul(x, x), x) for x in range(27)]
    traces = [add(x, add(frob[x], frob[frob[x]])) for x in range(27)]
    assert set(traces) == {0, 1, 2}
    table = [[add(x, (y, frob[y], frob[frob[y]])[traces[x]]) for y in range(27)]
             for x in range(27)]
    assert all(table[table[x][y]][z] == table[x][table[y][z]]
               for x, y, z in product(range(27), repeat=3))
    assert any(table[x][y] != table[y][x] for x, y in product(range(27), repeat=2))
    return table, {mul(x, x) for x in range(1, 27)}


def words(table, left, right):
    """Return a two-generator Cayley spanning tree when the pair generates."""
    seen = {0}
    tree = []
    queue = deque([0])
    while queue:
        x = queue.popleft()
        for j, y in enumerate((left, right)):
            z = table[x][y]
            if z not in seen:
                seen.add(z)
                queue.append(z)
                tree.append((x, j, z))
    return tree


def all_automorphisms(table):
    n = len(table)
    for g, h in product(range(n), repeat=2):
        tree = words(table, g, h)
        if len(tree) == n-1:
            break
    else:
        raise AssertionError("no generating pair")
    for a, b in product(range(n), repeat=2):
        image = [0]*n
        for x, j, z in tree:
            image[z] = table[image[x]][(a, b)[j]]
        if len(set(image)) != n:
            continue
        if all(image[table[x][y]] == table[image[x]][image[y]]
               for x, y in product(range(n), repeat=2)):
            yield image


def main():
    cyclic = [[(x+y) % 4 for y in range(4)] for x in range(4)]
    klein = [[x ^ y for y in range(4)] for x in range(4)]
    counts = [isotopies(a, b) for a,b in ((cyclic, cyclic), (klein, klein), (cyclic, klein))]
    assert counts == [32, 96, 0]
    print("Full three-axis relabeling counts for C4/C4, V4/V4 and C4/V4:", counts)

    group, d = group27()
    inverse = [row.index(0) for row in group]
    e = {inverse[x] for x in d}
    assert len(d) == 13 and d.isdisjoint(e) and d | e == set(range(1, 27))
    for subset in (d, e):
        diff = Counter(group[x][inverse[y]] for x,y in product(subset, repeat=2))
        assert [diff[i] for i in range(27)] == [13] + [6]*26
    etranslates = {frozenset(group[a][x] for x in e) for a in range(27)}
    automorphisms = list(all_automorphisms(group))
    assert len(automorphisms) == 54
    assert all(frozenset(phi[x] for x in d) not in etranslates for phi in automorphisms)
    assert all((group[group[x][y]][z] in d) ==
               (group[group[inverse[z]][inverse[y]]][inverse[x]] in e)
               for x,y,z in product(range(27), repeat=3))
    print("27-point inverse pair: 54 group automorphisms, 0 equivalences, 19683 matching entries.")


if __name__ == "__main__":
    main()
