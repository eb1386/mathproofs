"""Exact integer checks for the high-face-width four-color obstruction."""

from collections import Counter, deque
from itertools import combinations, permutations, product


def grid(k):
    def v(i, j):
        return k*i + j
    faces = [(v(i,j), v(i+1,j), v(i+1,j+1), v(i,j+1))
             for i in range(k-1) for j in range(k-1)]
    faces.extend((v(k-1,j), v(0,k-1-j), v(0,k-2-j), v(k-1,j+1)) for j in range(k-1))
    faces.extend((v(i,k-1), v(i+1,k-1), v(k-2-i,0), v(k-1-i,0)) for i in range(k-1))
    return faces


def edge_set(faces):
    return {tuple(sorted((v,w))) for face in faces for v,w in zip(face,face[1:]+face[:1])}


def adjacency(faces):
    graph = {}
    for u,v in edge_set(faces):
        graph.setdefault(u,set()).add(v)
        graph.setdefault(v,set()).add(u)
    return graph


def triangles(faces, first_center):
    return [(u,v,first_center+i) for i,face in enumerate(faces)
            for u,v in zip(face,face[1:]+face[:1])]


def bipartite(graph, removed):
    color = {}
    for start in graph.keys() - removed:
        if start in color:
            continue
        color[start] = 0
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in graph[v] - removed:
                if w in color:
                    if color[v] == color[w]:
                        return False
                else:
                    color[w] = 1-color[v]
                    queue.append(w)
    return True


def colorings(graph, colors, initial, all_solutions=False):
    assigned = dict(initial)
    if any(assigned[u] == assigned[v] for u in assigned for v in graph[u] & assigned.keys()):
        return iter(())
    def extend():
        if len(assigned) == len(graph):
            yield dict(assigned)
            return
        def key(v):
            return len({assigned[w] for w in graph[v] if w in assigned}), len(graph[v])
        v = max(graph.keys() - assigned.keys(), key=key)
        forbidden = {assigned[w] for w in graph[v] if w in assigned}
        for c in range(colors):
            if c not in forbidden:
                assigned[v] = c
                for witness in extend():
                    yield witness
                    if not all_solutions:
                        return
                del assigned[v]
    return extend()


def annulus(outer, inner):
    return [(outer[i],outer[(i+1)%6],inner[(i+1)%6],inner[i]) for i in range(6)]


def rim_patterns(outside, boundary):
    valid = []
    for word in product(range(4), repeat=6):
        if tuple(dict.fromkeys(word)) != tuple(range(max(word)+1)):
            continue
        if any(word[i] == word[(i+1)%6] for i in range(6)):
            continue
        if next(colorings(outside, 4, dict(zip(boundary,word))), None) is not None:
            valid.append(word)
    return valid


def forced_centers():
    transitions = 0
    for triple in permutations(range(4), 3):
        outer = triple*2
        missing, = set(range(4)) - set(triple)
        for shift in (0,1,2):
            inner = outer[shift:] + outer[:shift]
            if any(x == y for x, y in zip(outer, inner)):
                continue
            for face in annulus(outer, inner):
                assert set(range(4))-set(face) == {missing}
            transitions += 1
    assert transitions == 48
    return transitions


def instance(k, layers):
    assert k >= 3 and layers >= 1
    old_faces = grid(k)
    faces = [f for f in old_faces if 0 not in f]
    boundary = (1,k+1,k,k*(k-1)-1,k*k-1,k*k-2)
    assert len(set(boundary)) == 6
    removed = [f for f in old_faces if 0 in f]
    counts = Counter(e for f in removed for e in edge_set([f]))
    assert edge_set([boundary]) == {e for e,c in counts.items() if c==1}
    assert len(removed)==3
    old = adjacency(faces)
    assert not bipartite(old,set())
    colors = {}
    for v in old:
        i,j = divmod(v,k)
        colors[v] = 2 if i==j else (i+j+int(i>j))%2
    assert all(colors[u]!=colors[v] for u,v in edge_set(faces))
    original_faces = list(faces)
    base_boundary = boundary
    next_vertex = k*k
    for level in range(1,layers+1):
        inner = tuple(range(next_vertex,next_vertex+6))
        next_vertex += 6
        faces.extend(annulus(boundary,inner))
        for index, v in enumerate(inner):
            colors[v] = colors[base_boundary[(index+level)%6]]
        boundary = inner
    faces.append(boundary)
    tri = triangles(faces,next_vertex)
    colors.update({next_vertex+i:3 for i in range(len(faces))})
    graph = adjacency(tri)
    assert colors.keys() == graph.keys()
    assert all(colors[v]!=colors[w] for v,w in edge_set(tri))
    assert all(len(ns)%2==0 for ns in graph.values())
    assert max(map(len,graph.values())) <= 10
    assert len(graph)==2*k*k-4+12*layers
    assert len(edge_set(tri))==3*(len(graph)-1)
    assert len(tri)==2*(len(graph)-1)
    if k <= 4:
        for size in range(k-1):
            assert all(not bipartite(old,set(s)) for s in combinations(old,size))
        outside = adjacency(triangles(original_faces,k*k))
        assert rim_patterns(outside,base_boundary) == [(0,1,2,0,1,2)]
    assert min(Counter(colors.values()).values()) <= 2*layers+k-1
    return len(graph),max(map(len,graph.values())),2*layers+2


if __name__=="__main__":
    b0=tuple(range(6))
    b1=tuple(range(6,12))
    band=adjacency(triangles(annulus(b0,b1),12))
    total=0
    for coloring in colorings(band,3,{},True):
        total+=1
        assert len({coloring[v] for v in range(12,18)})==1
        assert len({coloring[v] for v in b0})==2
        assert all(coloring[b0[i]]==coloring[b0[(i+2)%6]] for i in range(6))
    assert total==6
    print("three-colorings of an isolated annular band",total)
    print("allowed labeled triangle transitions",forced_centers())
    for k in range(3,11):
        n,degree,minimum=instance(k,k*k)
        assert 7*minimum>n
        print(f"k {k} order {n} maximum degree {degree} guaranteed vertices per color {minimum}")
