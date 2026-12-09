"""Independent exact verifier for Morgan's two-block, five-level maximum. Python 3.10+."""

from collections import Counter, defaultdict
from itertools import combinations, permutations


PERMUTATIONS = tuple(permutations(range(5)))


def normalized_squares():
    """Enumerate symbols as disjoint permutation matrices with prescribed first-row cells."""
    options = [[] for _ in range(5)]
    for p in PERMUTATIONS:
        mask = sum(1 << (5 * r + col) for r, col in enumerate(p))
        options[p[0]].append(mask)

    def place(masks, occupied):
        if len(masks) == 5:
            yield tuple(masks)
            return
        for mask in options[len(masks)]:
            if not occupied & mask:
                yield from place(masks + [mask], occupied | mask)

    return tuple(place([], 0))


def values(masks):
    return bytes(next(s for s, mask in enumerate(masks) if mask & (1 << i)) for i in range(25))


def fixed_canonical(square):
    """Minimize under independent row and column permutations, keeping all five symbol names."""
    rows = [square[i:i + 5] for i in range(0, 25, 5)]
    encodings = []
    for first in rows:
        order = [first.index(s) for s in range(5)]
        remaining = sorted(bytes(row[j] for j in order) for row in rows if row != first)
        encodings.append(bytes(range(5)) + b"".join(remaining))
    return min(encodings)


def mask_table(board):
    return tuple(sum(1 << i for i, v in enumerate(board) if v == x) for x in range(5))


def symbol_canonical(board):
    return min(fixed_canonical(bytes(p[x] for x in board)) for p in PERMUTATIONS)


def signatures(anchor, square):
    cells = tuple(tuple((mask & a).bit_count() for a in anchor) for mask in square)
    if any(count > 2 for column in cells for count in column):
        return None
    return cells


def second_layer_catalog(anchor, squares):
    # The labels in the second square remain free after fixing the first row of the first square.
    catalog = defaultdict(list)
    for square in squares:
        signature = signatures(anchor, square)
        if signature is None:
            continue
        for p in PERMUTATIONS:
            key = tuple(signature[i] for i in p)
            catalog[key].append(tuple(square[i] << 25 for i in p))
    return catalog


def join(first_anchor, squares, catalog):
    treatments = []
    for square in squares:
        signature = signatures(first_anchor, square)
        if signature is None:
            continue
        target = tuple(tuple(2 - count for count in v) for v in signature)
        for second in catalog.get(target, ()):
            treatments.append(tuple(x | y for x, y in zip(square, second)))
    assert len(treatments) == len(set(treatments))
    return treatments


def graph(treatments):
    # A candidate treatment survives a single fiber if every one of its five intersections is 2.
    occurrences = defaultdict(int)
    for i, t in enumerate(treatments):
        for fiber in t:
            occurrences[fiber] |= 1 << i
    all_vertices = (1 << len(treatments)) - 1
    allowed = {}
    for f in occurrences:
        forbidden = 0
        for g, vertices in occurrences.items():
            if (f & g).bit_count() != 2:
                forbidden |= vertices
        allowed[f] = all_vertices ^ forbidden
    result = []
    for t in treatments:
        neighbors = all_vertices
        for fiber in t:
            neighbors &= allowed[fiber]
        result.append(neighbors)
    return result


def three_color(adjacency):
    classes = [0, 0, 0]
    for i in sorted(range(len(adjacency)), key=lambda v: -adjacency[v].bit_count()):
        for c in range(3):
            if not classes[c] & adjacency[i]:
                classes[c] |= 1 << i
                break
        else:
            raise ValueError("the greedy coloring did not produce a certificate")
    assert sum(mask.bit_count() for mask in classes) == len(adjacency)
    assert all(not (left & right) for left, right in combinations(classes, 2))
    for mask in classes:
        members = mask
        while members:
            bit = members & -members
            assert not (adjacency[bit.bit_length() - 1] & mask)
            members ^= bit
    return classes


def verify_lower_bound():
    first_layers = [bytes((s * row + col) % 5 for row in range(5) for col in range(5)) for s in range(1, 5)]
    for board in first_layers:
        assert all(len(set(board[5*i:5*i+5])) == len(set(board[i::5])) == 5 for i in range(5))
    for left, right in combinations(first_layers, 2):
        counts = Counter(zip(left + left, right + right))
        assert len(counts) == 25 and set(counts.values()) == {2}
    return len(first_layers)


def main():
    if not __debug__:
        raise RuntimeError("run without -O so that every certificate assertion is checked")
    squares = normalized_squares()
    assert len(squares) == len(set(squares)) == 1344
    fixed_orbits = Counter(fixed_canonical(values(s)) for s in squares)
    symbol_orbits = Counter()
    for board, count in fixed_orbits.items():
        symbol_orbits[symbol_canonical(board)] += count
    assert sorted(fixed_orbits.values()) == [24] * 6 + [120] * 10
    assert sorted(symbol_orbits.values()) == [144, 1200]
    histogram = Counter()
    upper = 1
    for second in sorted(fixed_orbits):
        catalog = second_layer_catalog(mask_table(second), squares)
        for first in sorted(symbol_orbits):
            treatments = join(mask_table(first), squares, catalog)
            adjacency = graph(treatments)
            classes = three_color(adjacency)
            upper = max(upper, 1 + sum(bool(mask) for mask in classes))
            degree_sum = sum(v.bit_count() for v in adjacency)
            assert degree_sum % 2 == 0
            histogram[len(treatments), degree_sum // 2] += 1
    lower = verify_lower_bound()
    assert lower == upper
    print(f"Latin squares with fixed first row = {len(squares)}")
    print(f"first-layer symbol-isotopy classes = {len(symbol_orbits)}, second-layer fixed-symbol classes = {len(fixed_orbits)}")
    print("anchored graphs (vertices, edges, occurrences):")
    for (vertices, edges), count in sorted(histogram.items()):
        print(vertices, edges, count)
    print(f"proper three-colorings verified = {sum(histogram.values())}")
    print(f"four-treatment construction verified = {lower}, two-block order-five maximum = {upper}")


if __name__ == "__main__":
    main()
