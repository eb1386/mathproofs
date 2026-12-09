"""Verify both self-adjoint Taniguchi examples using the original plane counts."""

from collections import Counter
from itertools import combinations, product


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 32:
            a ^= 37  # t^5 + t^2 + 1
    return result


def power(a, exponent):
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, a)
        a = multiply(a, a)
        exponent >>= 1
    return result


def trace(a):
    result = 0
    for _ in range(5):
        result ^= a
        a = multiply(a, a)
    assert result in (0, 1)
    return result


def pack(x, y):
    return x | (y << 5)


def verify(h):
    assert {power(2, i) for i in range(31)} == set(range(1, 32))
    basis = (3, 5, 17, 12, 26)
    assert all(trace(multiply(b, c)) == (i == j)
               for i, b in enumerate(basis) for j, c in enumerate(basis))
    bits = [sum(trace(multiply(x, b)) << j for j, b in enumerate(basis))
            for x in range(32)]
    assert set(bits) == set(range(32))
    decode = [bits.index(j) for j in range(32)]
    assert all(power(x, h + 1) ^ x ^ 1 for x in range(32))

    values = []
    for point in range(1024):
        x, y = decode[point & 31], decode[point >> 5]
        first = power(x, h + 1) ^ multiply(x, power(y, h)) ^ power(y, h + 1)
        second = multiply(x, power(y, h * h))
        values.append(pack(bits[first], bits[second]))
    assert values[0] == 0
    for direction in range(1, 1024):
        counts = Counter(values[x] ^ values[x ^ direction] for x in range(1024))
        assert len(counts) == 512 and set(counts.values()) == {2}

    normals = set()
    total_planes = 0
    labels_tested = 0
    rays = [(1, slope) for slope in range(32)] + [(0, 1)]
    for first, second in rays:
        normal = pack(bits[first], bits[second])
        hyperplane = [x for x in range(1, 1024) if (x & normal).bit_count() % 2 == 0]
        counts = [0] * 1024
        for x, y in combinations(hyperplane, 2):
            z = x ^ y
            if y < z:  # each {0,x,y,z} in a unique increasing order x<y<z
                counts[values[0] ^ values[x] ^ values[y] ^ values[z]] += 1
        assert counts[0] == 0 and sum(counts) == 43435
        for label in range(1, 1024):
            assert (label & values[normal]).bit_count() % 2 == (1 ^ (counts[label] % 2))
        labels_tested += 1023
        total_planes += sum(counts)

        value = values[normal]
        for scalar in range(1, 32):
            target = pack(bits[multiply(scalar, first)], bits[multiply(scalar, second)])
            out_first = multiply(power(scalar, h + 1), decode[value & 31])
            out_second = multiply(power(scalar, h * h + 1), decode[value >> 5])
            assert values[target] == pack(bits[out_first], bits[out_second])
            assert target not in normals
            normals.add(target)

    assert normals == set(range(1, 1024))
    assert total_planes == 1433355 and labels_tested == 33759
    example = values[pack(bits[1], bits[2])]
    example_pair = (decode[example & 31], decode[example >> 5])
    print(f"h = {h}, APN directions = 1023, orbit representatives = {len(rays)}")
    print(f"planes counted = {total_planes}, nonzero-label parity checks = {labels_tested}, "
          f"normals covered = {len(normals)}")
    print(f"F(1,t) = adjoint(1,t) = {example_pair} in polynomial-basis integer labels")


def path_endpoints(size, edges):
    neighbors = [[] for _ in range(size)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
        if len(neighbors[a]) > 2 or len(neighbors[b]) > 2:
            return None
    leaves = [v for v, adjacent in enumerate(neighbors) if len(adjacent) == 1]
    if len(leaves) != 2:
        return None
    previous, current = -1, leaves[0]
    visited = 1
    while current != leaves[1]:
        next_vertex, = (v for v in neighbors[current] if v != previous)
        previous, current = current, next_vertex
        visited += 1
    return tuple(leaves) if visited == size else None


def check_paths(m):
    z_edges = []
    w_edges = []
    for i in range(m):
        next_i = (i + 1) % m
        z_edges.append(((i, next_i), (i, m + next_i), (m + i, m + next_i)))
        w_edges.append((i, m + (i + 2) % m))
    fib = [0, 1]
    while len(fib) <= m + 1:
        fib.append(fib[-1] + fib[-2])
    expectations = (
        (1, z_edges[1:], w_edges, (fib[m - 1], 0, fib[m], fib[m - 1])),
        (2, z_edges, w_edges[1:], (fib[m - 2], 0, fib[m - 1] + fib[m + 1], fib[m - 2])),
    )
    for shift, choices, fixed, expected in expectations:
        totals = Counter()
        for chosen in product(*choices):
            leaves = path_endpoints(2 * m, (*fixed, *chosen))
            if leaves is not None:
                totals[leaves] += 1
        requested = ((0, shift), (shift, m), (0, m + shift), (m, m + shift))
        actual = tuple(totals[pair] for pair in requested)
        assert actual == expected
        assert all(count % 2 == 0 for pair, count in totals.items() if pair not in requested)
        print(f"m = {m}, shift = {shift}, path counts = {actual}")


if __name__ == "__main__":
    for exponent in (2, 4):
        verify(exponent)
    for dimension in range(5, 11):
        check_paths(dimension)
