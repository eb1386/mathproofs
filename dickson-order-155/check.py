"""Exact checks for the order-155 Dickson square image over the field of size 243."""

from collections import Counter
from itertools import combinations, product


def arithmetic():
    q = 243
    basis = (1, 3, 9, 27, 81)
    digits = [tuple(x // k % 3 for k in basis) for x in range(q)]
    add = [[sum((a + b) % 3 * k for a, b, k in zip(v, w, basis))
            for w in digits] for v in digits]
    neg = [add[x][x] for x in range(q)]
    powers, x = [], 1
    for _ in range(q - 1):
        powers.append(x)
        lead, rest = divmod(x, 81)
        # Multiply by t using t^5 = t-1.
        x = add[3 * rest][3 * lead + (-lead) % 3]
    assert x == 1 and set(powers) == set(range(1, q))
    log = {x: i for i, x in enumerate(powers)}
    mul = [[powers[(log[x] + log[y]) % 242] if x and y else 0
            for y in range(q)] for x in range(q)]
    return digits, add, neg, mul, powers[::2]


def plane_counts(patterns, digits, add, neg):
    basis = (1, 3, 9, 27, 81)
    counts = [Counter() for _ in patterns]
    full = Counter()
    visited = 0
    for i, j in combinations(range(5), 2):
        free = [(row, k) for row, pivot in enumerate((i, j))
                for k in range(pivot + 1, 5) if k != j]
        representatives = [v for v in range(243) if digits[v][i] == digits[v][j] == 0]
        for values in product(range(3), repeat=len(free)):
            rows = [basis[i], basis[j]]
            for (r, k), coefficient in zip(free, values):
                rows[r] += coefficient * basis[k]
            u, v = rows
            direction = [add[a][b] for a in (0, u, neg[u]) for b in (0, v, neg[v])]
            for rep in representatives:
                plane = frozenset(add[rep][a] for a in direction)
                assert len(plane) == 9
                visited += 1
                for index, D in enumerate(patterns):
                    if plane <= D:
                        full[index] += 1
                        counts[index].update(plane)
    assert visited == 32670
    return [sum(v >= 2 for v in c.values()) for c in counts], full


def main():
    digits, plus, neg, mul, squares = arithmetic()

    def power(x, n):
        value = 1
        while n:
            if n % 2:
                value = mul[value][x]
            x = mul[x][x]
            n //= 2
        return value

    def dickson(y, parameter, n):
        previous, current = 2, y
        for _ in range(1, n):
            previous, current = current, plus[mul[y][current]][neg[mul[parameter][previous]]]
        return current

    def ree_tits(y, positive):
        middle = power(y, 27)
        return plus[plus[power(y, 57)][middle if positive else neg[middle]]][neg[y]]

    def coulter_kosick(x):
        z = plus[power(x, 3)][neg[x]]
        value = neg[power(x, 2)]
        for exponent, positive in [(6, False), (36, False), (30, True), (28, True), (4, True)]:
            term = power(z, exponent)
            value = plus[value][term if positive else neg[term]]
        return value

    patterns = {
        "order 155": {dickson(x, 1, 155) for x in squares},
        "paley": set(squares),
        "ding-yuan +": {dickson(x, 2, 5) for x in squares},
        "ding-yuan -": {dickson(x, 1, 5) for x in squares},
        "ree-tits +": {ree_tits(x, True) for x in squares},
        "ree-tits -": {ree_tits(x, False) for x in squares},
        "order 7 +": {dickson(x, 1, 7) for x in squares},
        "order 7 -": {dickson(x, 2, 7) for x in squares},
        "coulter-kosick (vii)": {coulter_kosick(x) for x in range(1, 243)},
    }
    objects = list(patterns.values())
    source = objects[0]
    all_shifts = [sum(plus[x][shift] in source for x in source) for shift in range(1, 243)]
    assert set(all_shifts) == {60} and len(all_shifts) == 242
    assert 0 not in source and source.isdisjoint({neg[x] for x in source})
    plane_points, full_planes = plane_counts(objects, digits, plus, neg)
    assert plane_points[:8] == [55, 0, 35, 80, 70, 60, 36, 90]
    assert full_planes[0] == 15
    print(f"{len(squares)*2+1} points in the field, {len(source)} marked")
    print(f"{all_shifts[0]} overlaps after each of the {len(all_shifts)} nonzero shifts")
    print(f"{full_planes[0]} fully marked planes; {plane_points[0]} points lie on at least two")
    print("points on at least two fully marked planes in the seven earlier patterns: " +
          ", ".join(map(str, plane_points[1:8])))

    expected = [
        (10, 15, 15, 10), (20, 20, 20, 20), (10, 0, 0, 10),
        (25, 30, 30, 25), (20, 35, 35, 20), (20, 35, 35, 20),
        (20, 20, 20, 20), (30, 25, 25, 30), (30, 20, 20, 30),
    ]
    for (name, pattern), values in zip(patterns.items(), expected, strict=True):
        assert len(pattern) == 121
        assert {power(x, 3) for x in pattern} == pattern
        counts = []
        for j in range(1, 5):
            count = 0
            for x in pattern:
                y = power(x, 3**j)
                z = power(y, 3**j)
                pair = plus[x][y]
                count += pair in pattern and plus[pair][z] in pattern
            counts.append(count)
        assert tuple(counts) == values
        print(f"{name.lower()}: {', '.join(map(str, counts))}")

    frobenius = [power(x, 3) for x in range(243)]
    traces = []
    for x in range(243):
        trace = 0
        for _ in range(5):
            trace = plus[trace][x]
            x = frobenius[x]
        assert trace in (0, 1, 2)
        traces.append(trace)
    extended = dict(patterns)
    for name, pattern in patterns.items():
        dual = set()
        for b, row in enumerate(mul):
            signed = sum((traces[row[x]] == 1) - (traces[row[x]] == 2) for x in pattern)
            assert (signed == 0) if b == 0 else abs(signed) == 9
            if signed > 0:
                dual.add(b)
        assert len(dual) == 121 and {frobenius[x] for x in dual} == dual
        extended[f"dual {name}"] = dual

    counts = {}
    for name, pattern in extended.items():
        values = []
        for j in range(1, 5):
            count = 0
            for x in pattern:
                y = power(x, 3**j)
                z = power(y, 3**j)
                count += plus[x][neg[y]] in pattern and plus[plus[x][y]][z] in pattern
            values.append(count)
        counts[name] = tuple(values)
    assert counts["order 155"] == (30, 20, 35, 5)
    assert counts["dual order 155"] == (20, 50, 5, 15)
    assert [name for name, values in counts.items() if 30 in values] == ["order 155"]
    assert [name for name, values in counts.items() if 15 in values] == ["dual order 155"]
    print("among 18 primal and dual patterns, only order 155 attains 30 in the signed test")
    print("among 18 primal and dual patterns, only its dual attains 15 in the signed test")

    shared_basis = {4, 28, 165, 180, 228}
    for name, marked, size, frequency in [
        ("order 155", False, 26, 14),
        ("dual order 155", True, 29, 38),
    ]:
        pattern = extended[name]
        mask = sum(1 << x for x in pattern)
        translates = [sum(1 << plus[x][v] for x in pattern) for v in range(243)]
        basis = {
            u for u in range(243)
            if (u in pattern) == marked
            and sum((mask & translates[u] & shift).bit_count() == size for shift in translates) == frequency
        }
        assert basis == shared_basis
        orbit = [min(basis)]
        for _ in range(4):
            orbit.append(frobenius[orbit[-1]])
        assert set(orbit) == basis and frobenius[orbit[-1]] == orbit[0]
        span = {0}
        for b in orbit:
            span = {plus[x][y] for x in span for y in (0, b, neg[b])}
        assert len(span) == 243
        for u in basis:
            outgoing = {v for v in basis if plus[v][neg[u]] in pattern}
            incoming = {v for v in basis if plus[u][neg[v]] in pattern}
            assert (len(outgoing), len(incoming)) == (2, 2)
            assert outgoing.isdisjoint(incoming) and outgoing | incoming == basis - {u}
        print(f"{name}: a frobenius orbit of 5 spans the space and induces a regular tournament")


if __name__ == "__main__":
    main()
