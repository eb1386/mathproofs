"""Check the diagonal-path coloring on finite projective quadrangulations."""

from collections import Counter, deque
from itertools import combinations, product


def grid(k):
    def v(x, y):
        return k*x + y

    faces = [(v(x,y), v(x+1,y), v(x+1,y+1), v(x,y+1))
             for x in range(k-1) for y in range(k-1)]
    faces.extend((v(k-1,y), v(0,k-1-y), v(0,k-2-y), v(k-1,y+1))
                 for y in range(k-1))
    faces.extend((v(x,k-1), v(x+1,k-1), v(k-2-x,0), v(k-1-x,0))
                 for x in range(k-1))
    return faces


def fan(faces, size):
    a, b, c, d = faces[0]
    start = 1 + max(max(f) for f in faces)
    path = [b, *range(start, start+size), d]
    return faces[1:] + [(a,x,c,y) for x,y in zip(path, path[1:])]


def data(faces):
    edges = Counter()
    diagonal_pairs = []
    for a,b,c,d in faces:
        assert len({a,b,c,d}) == 4
        for x,y in ((a,b),(b,c),(c,d),(d,a)):
            edges[tuple(sorted((x,y)))] += 1
        diagonal_pairs.append(((a,c), (b,d)))
    n = max(max(edge) for edge in edges) + 1
    assert len(faces) == n-1 and len(edges) == 2*n-2
    assert set(edges.values()) == {2}
    return n, set(edges), diagonal_pairs


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def shortest_path(start, adj, goals):
    parent = {start: None}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        if v in goals:
            path = []
            while v is not None:
                path.append(v)
                v = parent[v]
            return path[::-1]
        for w in adj[v]:
            if w not in parent:
                parent[w] = v
                queue.append(w)
    raise AssertionError("diagonal graph does not reach an original neighbor")


def bipartite_after(adj, removed):
    color = {}
    for start in range(len(adj)):
        if start in removed or start in color:
            continue
        color[start] = 0
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in adj[v] - removed:
                if w in color:
                    if color[w] == color[v]:
                        return False
                else:
                    color[w] = 1 - color[v]
                    queue.append(w)
    return True


def optimum_second_color(adj):
    vertices = set(range(len(adj)))
    for size in range(len(adj)):
        for third in combinations(sorted(vertices), size):
            independent = set(third)
            if any(adj[x] & independent for x in third):
                continue
            for singleton in vertices - independent:
                if bipartite_after(adj, independent | {singleton}):
                    return size
    raise AssertionError("no singleton four-coloring")


def check(faces, exhaustive=False):
    n, edges, pairs = data(faces)
    original = graph(n, edges)
    diagonal = graph(n, (edge for pair in pairs for edge in pair))
    path = min((shortest_path(v,diagonal,original[v]) for v in range(n)), key=len)
    path_edges = {tuple(sorted(p)) for p in combinations(path,2)} & edges
    assert path_edges == {tuple(sorted((path[0], path[-1])))}
    colors = {v: 2 for v in path}
    colors[path[0]] = 3
    for start in range(n):
        if start in colors:
            continue
        colors[start] = 0
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in original[v]:
                if w not in colors:
                    colors[w] = 1-colors[v]
                    queue.append(w)
    assert all(colors[u] != colors[v] for u,v in edges)
    assert Counter(colors.values())[3] == 1
    selections = 0
    if exhaustive:
        assert optimum_second_color(original) == len(path)-1
        for bits in product((0,1), repeat=len(pairs)):
            parent = list(range(n))
            def find(u):
                while u != parent[u]:
                    u = parent[u]
                return u
            for pair, bit in zip(pairs, bits):
                u,v = pair[bit]
                parent[find(u)] = find(v)
            assert any(find(u) == find(v) for u,v in edges)
            selections += 1
    return n, max(map(len, original)), len(path)-1, selections


if __name__ == "__main__":
    for k in range(2,17):
        n, degree, r, selections = check(grid(k), k <= 4)
        print(f"k={k} n={n} degree={degree} second_class={r} selections={selections}")
    for size in (1,7,200):
        print("fan", size, check(fan(grid(3),size)))
