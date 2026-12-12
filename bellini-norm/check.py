"""Exhaustive census for the prescribed norm. Only the Python standard library is used."""
from collections import Counter
from itertools import combinations

ORD = 1023
if not __debug__:
    raise RuntimeError("run without -O to keep all certificate checks active")

def mul(a,b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 1024:
            a ^= 1033
    return out


def power(x,k):
    y = 1
    while k:
        if k & 1:
            y = mul(y,x)
        x = mul(x,x)
        k //= 2
    return y


def tr(x):
    out = 0
    for _ in range(10):
        out ^= x
        x = mul(x,x)
    assert out in (0,1)
    return out


def rank(rows):
    piv = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in piv:
                piv[p] = x
                break
            x ^= piv[p]
    return len(piv)


def inputs():
    assert len({power(2,i) for i in range(ORD)}) == ORD
    sub = [power(2,33*i) for i in range(5)]
    assert rank(sub) == 5 and all(power(x,32) == x for x in sub)
    tables = []
    for i in range(11):
        line = [mul(u,power(2,i)) for u in sub]
        rows = []
        for j,x in enumerate(line):
            for y in line[j+1:]:
                c = mul(x,mul(y,y)) ^ mul(y,mul(x,x))
                t = mul(x,power(y,8)) ^ mul(y,power(x,8))
                rows.append(sum(tr(mul(z,1<<r)) << (offset+r)
                                for offset,z in [(0,c),(10,t)] for r in range(10)))
        assert rank(rows)==10
        tables.append(rows)
    ok = []
    for g in range(1024):
        a = [0]*5
        u = 0
        for i in range(5):
            for j in range(i+1,5):
                a[i] |= ((g>>u)&1)<<j
                a[j] |= ((g>>u)&1)<<i
                u += 1
        ok.append(rank(a)==4)
    assert sum(ok)==868
    return tables, ok


def span(rows):
    S=[0]
    for x in rows:
        S.extend([x^y for y in S])
    return tuple(sorted(S))

def images(rows):
    for j in range(10):
        for i in range(341):
            yield i,j,span(rows)
            rows=[mul(x&1023,8) | (mul(x>>10,512)<<10) for x in rows]
        rows=[mul(x&1023,x&1023) | (mul(x>>10,x>>10)<<10) for x in rows]


def vertices():
    tables, ok = inputs()
    active = range(1, 1<<20)
    for rows in tables:
        def transform(x):
            return sum(((x & a).bit_count() & 1) << i for i,a in enumerate(rows))
        lo = [transform(x) for x in range(1024)]
        hi = [transform(x<<10) for x in range(1024)]
        active = [x for x in active if ok[lo[x&1023] ^ hi[x>>10]]]
    return active


def pivot(x):
    return 1 << (x.bit_length()-1)


def tails(pool):
    # Higher pivots, zero in the pivot column of the newly chosen row.
    return {p: [x for x in pool if x >= p+p and not (x&p)]
            for p in {pivot(x) for x in pool}}


def search():
    points = vertices()
    active = set(points)
    counts, orbit_sizes, hits = [0]*4, Counter(), []
    for v in points:
        if v not in active:
            continue
        orbit = {s[1] for i,j,s in images((v,))}
        assert min(orbit)==v and orbit <= active
        orbit_sizes[len(orbit)] += 1
        pool = sorted(x for x in active if not (x & pivot(v)) and x^v in active)
        valid = bytearray(1<<20)
        for x in pool:
            valid[x] = 1
        counts[0] += len(pool)
        after = tails(pool)
        for u in pool:
            W = [x for x in after[pivot(u)] if valid[x^u]]
            counts[1] += len(W)
            if len(W) < 3:
                continue
            ok, tw = set(W), tails(W)
            for w in W:
                Z = [x for x in tw[pivot(w)] if x^w in ok]
                counts[2] += len(Z)
                for z in Z:
                    p = pivot(z)
                    for t in Z:
                        if t >= p+p and not (t&p) and t^z in Z:
                            hits.append((v,u,w,z,t))
                            counts[3] += 1
        active.difference_update(orbit)
    print("admissible masks",len(points),"point orbits",sum(orbit_sizes.values()))
    print("rooted counts in dimensions 2 to 5",*counts,flush=True)
    assert not active and len(points) == 143902
    assert orbit_sizes == {3410:41,682:6}
    assert counts == [151240,1556460,4305,6]
    return hits


def classify(hits):
    covered, reps, sizes = set(), [], []
    for row in hits:
        assert rank(row)==5
        if span(row) in covered:
            continue
        orbit = {s for i,j,s in images(row)}
        assert covered.isdisjoint(orbit)
        covered.update(orbit)
        reps.append(row)
        sizes.append(len(orbit))
        print("orbit",len(orbit),"representative",*row)
    assert sizes == [22,682,682,22]
    print("embedded spaces",len(covered))
    assert len(covered)==1408
    return reps


def table(rows):
    sub = {0:0}
    for j in range(5):
        x = power(2,33*j)
        sub.update({t^x:w+(1<<j) for t,w in list(sub.items())})
    tab = []
    for z in range(1024):
        s, t = power(z,3), power(z,9)
        bits = sum(tr(mul(a&1023,s)^mul(a>>10,t)) << (5+i)
                   for i,a in enumerate(rows))
        tab.append(sub[power(z,33)] | bits)
    assert tab[0]==0
    return tab


def coordinates(tab):
    return [sum(((v>>j)&1)<<x for x,v in enumerate(tab)) for j in range(10)]


def verify_classes(reps):
    for row in reps:
        tab = table(row)
        for d in range(1,1024):
            assert len({tab[x^d]^tab[x] for x in range(1024)})==512
    for pure,mixed,i,e in [(0,1,201,6),(3,2,181,8)]:
        pure_space = span(reps[pure])
        assert pure_space==span([power(2,33*j+1)<<(0 if pure==0 else 10)
                                 for j in range(5)])
        def shift(a):
            return mul(mul(a&1023,a&1023),power(2,3*i)) | (
                mul(mul(a>>10,a>>10),power(2,9*i))<<10)
        mixed_tab = table([shift(a) for a in reps[mixed]])
        perm = [x^mul(power(2,32),power(x,1<<e)) for x in range(1024)]
        assert len(set(perm)) == 1024
        A = coordinates(table(reps[pure]))
        B = coordinates([mixed_tab[x] for x in perm])
        assert rank(A)==rank(B)==rank(A+B)==10
        print("mixed to pure witness",i,e)


def invariant(tab):
    # For each nonzero x find the unique component with x in its radical.
    normal = {}
    for x in range(1,1024):
        vals = [tab[x^b]^tab[x]^tab[b] for b in (1<<i for i in range(10))]
        assert rank(vals)==9
        normal[x] = next(y for y in range(1,1024)
                         if all((y&v).bit_count()%2==0 for v in vals))
    omega = power(2,341)
    assert all(normal[x]==normal[mul(x,omega)] for x in normal)
    rep = {y:x for x,y in normal.items()}
    assert len(rep)==341
    planes = set()
    for p,q in combinations(rep,2):
        x,y = rep[p],rep[q]
        masks = {p,q,normal[x^y],normal[x^mul(omega,y)],normal[x^mul(omega^1,y)]}
        assert len(masks)==5
        planes.add(tuple(sorted(masks)))
    assert len(planes)==5797
    hist = Counter(rank(s) for s in planes)
    assert set(hist) <= {4,5}
    return hist[4]


def mat_mul(A,B):
    C = []
    for x in A:
        y=0
        while x:
            bit=x & -x
            y^=B[bit.bit_length()-1]
            x^=bit
        C.append(y)
    return tuple(C)

def inv_mat(A):
    M=[(x<<10)^(1<<i) for i,x in enumerate(A)]
    for j in range(10):
        t=next((i for i in range(j,10) if M[i]&(1024<<j)),None)
        if t is None:
            return None
        M[j],M[t]=M[t],M[j]
        for i in range(10):
            if i!=j and M[i]&(1024<<j):
                M[i]^=M[j]
    return tuple(x&1023 for x in M)

def formula(tab,k):
    # Evaluate the norm after every explicit input substitution.
    words={0:0}
    for j,x in enumerate(coordinates(tab)):
        words.update({z^x:y+(1<<j) for z,y in list(words.items())})
    assert len(words)==1024
    sub = span([power(2,33*i) for i in range(5)])
    recovered=set()
    exp=[power(x,1<<(5+k)) for x in range(1024)]
    for t in sub:
        u=power(mul(2,t),32)
        images=[x^mul(u,y) for x,y in enumerate(exp)]
        assert len(set(images))==1024
        projections=coordinates([tab[x]&31 for x in images])[:5]
        recovered.add(span([words[y] for y in projections]))
    assert len(recovered)==32
    return recovered


def census(tab,k):
    # polar matrix for each component, encoded as a tuple of binary rows
    basis=[1<<i for i in range(10)]
    pol=[[tab[x^y]^tab[x]^tab[y] for y in basis] for x in basis]
    def mat(m):
        return tuple(sum(((z&m).bit_count()&1)<<i for i,z in enumerate(row))
                     for row in pol)
    M={x:mat(x) for x in range(1024)}
    masks={v:k for k,v in M.items()}
    assert len(masks)==1024
    invertible={x:A for x in M if (A:=inv_mat(M[x])) is not None}
    assert len(invertible)==682
    seeds=set()
    for x in range(1,1024):
        if x not in invertible: continue
        for y in range(x+1,1024):
            if x^y<y or y not in invertible or x^y not in invertible: continue
            # If seed, powers generated by x^{-1}y stay inside it.
            T=mat_mul(invertible[x],M[y])
            ids=[x,y]
            w=M[y]
            for i in range(2,5):
                w=mat_mul(w,T)
                m=masks.get(w)
                if m is None or m not in invertible: break
                ids.append(m)
            if len(ids)!=5 or rank(ids)!=5: continue
            s=span(ids)
            if s[1:3]!=(x,y): continue
            if all(a in invertible for a in s[1:]) and masks.get(mat_mul(w,T)) in s:
                seeds.add(s)
    assert len(seeds)==32
    assert seeds==formula(tab,k)
    print("projection formula matches all",len(seeds),"for k",k)
    norm=tuple(range(32))
    assert norm in seeds
    other=[set(s) for s in sorted(seeds) if s!=norm]
    assert all(len(s & set(norm))==1 for s in other)
    assert all(len(s & t)==2 for s,t in combinations(other,2))
    members={}
    for i,s in enumerate(other):
        for y in s-{0}:
            members[y]=members.get(y,0) | (1<<i)
    assert Counter(m.bit_count() for m in members.values())=={1:496,3:155}
    triples={m for m in members.values() if m.bit_count()==3}
    assert len(triples)==155
    # Label the 31 spaces in F2^31 modulo the binary triple relations.
    pivots={}
    def reduce_vector(x):
        for j in range(30,-1,-1):
            if x & (1<<j):
                x ^= pivots.get(j,0)
        return x
    for m in sorted(triples):
        z=reduce_vector(m)
        if z:
            pivots[z.bit_length()-1]=z
    assert len(pivots)==26
    labels=[reduce_vector(1<<i) for i in range(31)]
    assert 0 not in labels and len(set(labels))==31
    assert rank(labels)==5
    for a,b in combinations(range(31),2):
        c=labels.index(labels[a]^labels[b])
        assert (1<<a)|(1<<b)|(1<<c) in triples
    print("norm projections",len(seeds),"isolated",1,"points",len(labels),"lines",len(triples))


if __name__ == "__main__":
    reps = classify(search())
    verify_classes(reps)
    values = [invariant(table(row)) for row in reps]
    print("rank-four plane counts",*values)
    assert values==[0,0,31,31]
    print("extended affine classes",len(set(values)))
    for k,row in [(1,reps[0]),(3,reps[3])]:
        census(table(row),k)
