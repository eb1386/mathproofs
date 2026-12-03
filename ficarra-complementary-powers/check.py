"""Exact checks of lexicographic exchange for gradients of complementary powers.

Default: standard library only. --atlas-seven adds one connected-tail labeling of
every connected seven-vertex graph, using NetworkX only to supply the graphs.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random


def require(test, message):
    if not test:
        raise ArithmeticError(message)


@cache
def encoding(n, k):
    weights = [(k + 1) ** i for i in range(n)]
    digits = [tuple(value // w % (k + 1) for w in weights)
              for value in range((k + 1) ** n)]
    return weights, digits


def literal_layers(n, edges, k):
    """Multiply genuine complementary monomials, then repeatedly delete letters."""
    w, digits = encoding(n, k)
    generators = [sum(w) - w[x] - w[y] for x, y in edges]
    layer = {0}
    for _ in range(k):
        layer = {g + h for g in layer for h in generators}
    for degree in range(k * (n - 2), -1, -1):
        require(layer and all(sum(digits[g]) == degree for g in layer), "degree")
        yield layer
        layer = {g - w[i] for g in layer for i, value in enumerate(digits[g]) if value}


def exchange_failure(n, k, layer):
    """At every common prefix, test every generator with a smaller next digit."""
    weights, digits = encoding(n, k)
    for i, wi in enumerate(weights[:-1]):
        largest = {}
        for g in layer:
            prefix = g % wi
            largest[prefix] = max(largest.get(prefix, 0), digits[g][i])
        for g in layer:
            if digits[g][i] < largest[g % wi]:
                if not any(digits[g][j] and g + wi - weights[j] in layer
                           for j in range(i + 1, n)):
                    return digits[g], i
    return None


def ordered_graphs(n):
    """All graphs in these labels with isolates first and the rest suffix-connected."""
    for size in range(2, n + 1):
        options = []
        for x in range(n - size, n - 1):
            upper = [(x, y) for y in range(x + 1, n)]
            options.append([tuple(edge for bit, edge in enumerate(upper) if mask >> bit & 1)
                            for mask in range(1, 1 << len(upper))])
        for choices in product(*options):
            yield tuple(edge for row in choices for edge in row)


def all_seven():
    import networkx as nx

    for graph in nx.graph_atlas_g():
        if len(graph) == 7 and nx.is_connected(graph):
            # Reversing breadth-first traversal leaves a larger-labelled parent.
            order = list(nx.bfs_tree(graph, 0))[::-1]
            label = {x: i for i, x in enumerate(order)}
            yield tuple((label[a], label[b]) for a, b in graph.edges)


def check_graphs(n, graphs, max_power):
    count = layers = generators = 0
    for edges in graphs:
        count += 1
        for k in range(1, max_power + 1):
            for number, layer in enumerate(literal_layers(n, edges, k)):
                failure = exchange_failure(n, k, layer)
                require(failure is None, (n, k, edges, number, failure))
                layers += 1
                generators += len(layer)
    return count, layers, generators


def degrees(n, edges):
    values = [0] * (n + 1)
    for x, y in edges:
        values[x] += 1
        values[y] += 1
    return values


def sampled_representation(rng, n, edges, k, tokens):
    result = [rng.choice(edges) for _ in range(k)]
    values = degrees(n, result)
    for _ in range(tokens):
        site = rng.choice([x for x in range(n) if values[x] < k])
        result.append((site, n))
        values[site] += 1
    return result


def switch_trail(n, edges, k, tokens, red, blue):
    """Perform the proof on individual edge copies and verify each intermediate count."""
    a, b = degrees(n, red), degrees(n, blue)
    i = next((x for x in range(n) if a[x] != b[x]), None)
    if i is None:
        return ()
    if a[i] < b[i]:
        return switch_trail(n, edges, k, tokens, blue, red)
    deficit = next(x for x in range(i + 1, n) if a[x] < b[x])
    events = []
    if not any(i in edge for edge in edges):
        result = red.copy()
        result.remove((i, n))
        result.append((deficit, n))
        target = deficit
        events.append("isolated")
    else:
        both = red + blue
        split = len(red)
        incidences = [[[], []] for _ in range(n + 1)]
        for eid, (x, y) in enumerate(both):
            incidences[x][eid >= split].append(eid)
            incidences[y][eid >= split].append(eid)
        partner = {}
        for x, (rs, bs) in enumerate(incidences):
            for r, s in zip(rs, bs):
                partner[x, r], partner[x, s] = s, r
        eid = next(e for e in incidences[i][0] if (i, e) not in partner)
        x = i
        trail = set()
        visits = 0
        while True:
            require(eid not in trail, "a path from an unpaired half-edge repeated a copy")
            trail.add(eid)
            left, right = both[eid]
            x = right if left == x else left
            visits += x == n
            if (x, eid) not in partner:
                break
            eid = partner[x, eid]
        if visits:
            events.append("via star")
        if visits >= 2:
            events.append("repeated star")
        result = [edge for idx, edge in enumerate(both)
                  if (idx < split) != (idx in trail)]
        odd = eid < split
        require(sum(n in edge for edge in result) == tokens, "token count changed")
        require(len(result) == split - int(odd), "wrong parity at endpoint")
        if not odd:
            target = x
            require(a[x] < b[x] and x > i, "blue endpoint")
            events.append("even")
        else:
            require(a[x] > b[x] and x >= i, "red endpoint")
            events.append("odd")
            if x == i:
                events.append("coincident endpoints")
            neighbors = [right if left == x else left for left, right in edges
                         if left == x or right == x]
            target = max(neighbors)
            require(target > i, "no later real neighbor")
            if x == n - 1:
                events.append("last endpoint")
            result.append((x, target))
            if a[target] == k:
                require(degrees(n, result)[target] == k + 1, "saturation count")
                result.remove((target, n))
                result.append((deficit, n))
                target = deficit
                events.append("saturated")
    expected = a.copy()
    expected[i] -= 1
    expected[target] += 1
    require(degrees(n, result) == expected and target > i and max(expected[:-1]) <= k,
            "incorrect lexicographic exchange")
    require(sum(n not in edge for edge in result) == k and expected[n] == tokens,
            "incorrect real-edge or token totals")
    return events


def main(extended, max_power):
    path = tuple((i, i + 1) for i in range(4))
    profiles = [len(layer) for layer in literal_layers(5, path, 2)]
    require(profiles == [10, 27, 38, 28, 15, 5, 1], "five-vertex path")
    for n in range(2, 6):
        print(f"ordered n={n}: graphs, layers, generators", *check_graphs(n, ordered_graphs(n), 3))
    # In a matching of two disjoint edges even the original generators fail.
    bad = next(literal_layers(4, ((0, 1), (2, 3)), 1))
    require(exchange_failure(4, 1, bad) is not None, "disconnected control")
    rng = Random(104729)
    events = Counter()
    for _ in range(25000):
        n = rng.randrange(4, 10)
        first = rng.randrange(n - 1)
        edges = [(x, rng.randrange(x + 1, n)) for x in range(first, n - 1)]
        edges = sorted(set(edges) | {edge for edge in combinations(range(first, n), 2)
                                     if rng.randrange(4) == 0})
        k = rng.randrange(1, 5)
        tokens = rng.randrange((n - 2) * k + 1)
        red = sampled_representation(rng, n, edges, k, tokens)
        blue = sampled_representation(rng, n, edges, k, tokens)
        events.update(switch_trail(n, edges, k, tokens, red, blue))
    require(all(events[key] for key in ("isolated", "even", "odd", "coincident endpoints",
                                        "via star", "repeated star", "last endpoint", "saturated")),
            ("missing trail branch", events))
    print("literal trail controls", dict(sorted(events.items())))
    if extended:
        print("seven-vertex atlas: graphs, layers, generators",
              *check_graphs(7, all_seven(), max_power), flush=True)
    print("the five-vertex path squared has successive generator counts",
          ", ".join(map(str, profiles)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-seven", action="store_true")
    parser.add_argument("--max-power", type=int, choices=range(1, 5), default=3)
    options = parser.parse_args()
    main(options.atlas_seven, options.max_power)
