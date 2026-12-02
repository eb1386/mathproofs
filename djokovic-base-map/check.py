"""Counterexamples to Djokovic's Section 3 question (arXiv:1002.4008).

Run with Python 3.10 or later. A plus denotes +1 and a minus denotes -1.
The base-sequence equivalence operations are T1 through T5 of arXiv:1002.1414.
"""

from functools import cache
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import gcd
from operator import xor


FIRST = ("-++++", "+---+", "+-++", "+-++")
SECOND = ("+-+++", "--+++", "++-+", "++-+")


def require(test, message):
    if not test:
        raise ValueError(message)


def negate(s):
    return s.translate(str.maketrans("+-", "-+"))


@cache
def autocorrelations(s):
    return tuple(sum(1 if a == b else -1 for a, b in zip(s, s[j:]))
                 for j in range(1, len(s)))


def base(w):
    n = len(w[2])
    require(tuple(map(len,w)) == (n+1,n+1,n,n), "incorrect word lengths")
    a,b,c,d = map(autocorrelations,w)
    return all(x+y+z+t == 0 for x,y,z,t in zip(a,b,c+(0,),d+(0,)))


def elementary(words):
    for i,w in enumerate(words):
        yield words[:i] + (negate(w),) + words[i+1:]
        yield words[:i] + (w[::-1],) + words[i+1:]
    a,b,c,d = words
    yield b,a,c,d
    yield a,b,d,c
    # T4 negates both columns of the two checkerboard quads, numbered 4 and 5.
    v,u = list(c),list(d)
    for i in range(len(c)//2):
        j = len(c)-1-i
        if c[i] != c[j] and d[i] == c[j] and d[j] == c[i]:
            v[i],v[j],u[i],u[j] = c[j],c[i],d[j],d[i]
    yield a,b,"".join(v),"".join(u)
    yield tuple("".join(negate(ch) if i%2 else ch for i,ch in enumerate(w)) for w in words)


def orbit_size(seed, remaining):
    seen = {seed}
    pending = [seed]
    while pending:
        for word in elementary(pending.pop()):
            if word not in seen:
                require(word in remaining, "elementary operation left its base-sequence orbit")
                seen.add(word)
                pending.append(word)
    remaining.difference_update(seen)
    return len(seen)


def census(n):
    long = ["".join(w) for w in product("+-",repeat=n+1)]
    short = ["".join(w) for w in product("+-",repeat=n)]
    remaining = {w for w in product(long,long,short,short) if base(w)}
    sizes = []
    while remaining:
        sizes.append(orbit_size(min(remaining),remaining))
    return sorted(sizes)


def matrix(words):
    a,b,c,d = words
    blocks = (a+c, a+negate(c), b+d, b+negate(d))
    m = len(blocks[0])
    labels = ((1,2,3,4),(-2,1,-4,3),(-3,4,1,-2),(-4,-3,2,1))
    out = []
    for i in range(4*m):
        u,x = divmod(i,m)
        row = []
        for j in range(4*m):
            v,y = divmod(j,m)
            label = labels[u][v]
            if u == v:
                index = y-x
            elif u == 0 or v == 0:
                index = -1-x-y
            else:
                index = 1+x+y
            value = 1 if blocks[abs(label)-1][index % m] == "+" else -1
            row.append(value if label > 0 else -value)
        out.append(row)
    return out


def golay(p,q):
    return len(p)==len(q) and all(a+b==0 for a,b in zip(autocorrelations(p),autocorrelations(q)))


def doubled(p,q):
    return p+q,p+negate(q)


def alternate(word):
    return "".join(negate(x) if i%2 else x for i,x in enumerate(word))


def long_difference_orbit(v):
    return {tuple(sign*((-1)**(twist*i))*x for i,x in enumerate(v))
            for sign,twist in product((1,-1),(0,1))}


def family_control(p,q,lag=None,dense=False):
    """Check a seed of the general collision, using actual cyclic sign words."""
    n=len(p)
    require(golay(p,q), "Golay input")
    first=(p+"+",negate(p)+"+",q,q)
    second=("+"+q,"-"+q,p,p)
    require(base(first) and base(second), "two constructed base sequences")
    actual=[tuple(a-b for a,b in zip(autocorrelations(w[0]),autocorrelations(w[1])))
            for w in (first,second)]
    expected=[tuple(2 if c=="+" else -2 for c in w) for w in (p[::-1],q)]
    require(actual==expected, "actual positive-lag difference vectors")
    if lag is None:
        require(actual[1] not in long_difference_orbit(actual[0]), "difference-vector separator")
    else:
        require(0<lag<n and lag%2==0 and autocorrelations(p)[lag-1]!=0, "even-lag separator")
        totals=[sum(autocorrelations(w)[lag-1] for w in words[:2]) for words in (first,second)]
        require(totals==[2*autocorrelations(p)[lag-1],-2*autocorrelations(p)[lag-1]],
                "constructed long-row lag sums")
    def blocks(words):
        a,b,c,d=words
        return a+c,a+negate(c),b+d,b+negate(d)
    out=blocks(second)
    require(tuple(w[n:]+w[:n] for w in blocks(first)) ==
            (out[0],negate(out[3]),out[1],negate(out[2])), "four rotations")
    if dense:
        h,k=matrix(first),matrix(second)
        m=2*n+1
        sign=(1,-1,1,-1)
        perm=(0,3,1,2)
        rows=[m*perm[u]+(x-(u==0))%m for u,x in product(range(4),range(m))]
        cols=[m*perm[u]+(x+(n if u==0 else -n))%m for u,x in product(range(4),range(m))]
        require(sorted(rows)==sorted(cols)==list(range(4*m)), "family signed permutations")
        require(all(h[i][j]==sign[i//m]*sign[j//m]*k[v][w]
                    for i,v in enumerate(rows) for j,w in enumerate(cols)), "family entry identity")


def family_examples():
    # Start with the length-two Golay pair and repeatedly apply standard doubling.
    f,g="++","+-"
    lengths=[]
    while len(f)<=64:
        x,y=doubled(f,g)
        p,q=doubled(x,y[::-1])
        end=1 if x[-1]==x[-2] else -1
        require(autocorrelations(p)[1]==-2*end, "two boundary terms at lag two")
        family_control(p,q,2,dense=len(p)<=32)
        lengths.append(len(p))
        f,g=doubled(f,g)
    require(lengths==[8,16,32,64,128,256], "powers of two checked")
    # An independently enumerated length-ten Golay pair also tests a non-power-of-two seed.
    f,g="++-+++++--","++-+-+--++"
    family_control(f,g,6,dense=True)
    x,y=doubled(f,g)
    p,q=doubled(x,y[::-1])
    family_control(p,q,2,dense=True)
    print("the Golay construction checks at n = 8, 16, 32, 64, 128 and 256")
    print("two non-power-of-two controls pass at n = 10 and 40")

    # Golay and Jauregui seeds, recorded by Jonathan Jedwab and Matthew Parker,
    # J. Combinatorial Designs, doi:10.1002/jcd.20222, equations (9)-(11).
    examples=(("+++-","++-+"),("++--+++-+-","+++++-+--+"),
              ("++-+-+--++","++-+++++--"),
              ("++++-++--+-+-+--+-+++--+++","++++-++--+-+++++-+---++---"))
    chosen=[]
    for p,q in examples:
        require(golay(p,q), "published Golay seed")
        orbit={p[::-1],negate(p[::-1]),alternate(p[::-1]),negate(alternate(p[::-1]))}
        direction=0 if q not in orbit else 1
        oriented=q[::-1] if direction else q
        family_control(p,oriented,dense=True)
        chosen.append(direction)
    require(chosen==[1,0,0,0], "chosen seed orientations")
    print("at length 4 reversing the second Golay word separates the two inputs")
    print("both published length-10 pairs and the length-26 pair work in their listed directions")


def check_smallest_counterexample():
    for words in (FIRST,SECOND):
        require(base(words), "nonzero aperiodic correlation at some positive shift")
    for n,size in enumerate(([32],[128],[256]),1):
        require(census(n)==size, "small-degree minimality check")
    print("there is one base-sequence class at each of n = 1, 2 and 3")
    for words,expected,pairs in ((FIRST,4,2),(SECOND,-4,1)):
        lags = [autocorrelations(w) for w in words[:2]]
        invariant = sum(s[0]**2*s[1] for s in lags)
        require(invariant==expected, "long-pair invariant")
        unique = [w for w,s in zip(words,lags) if s[0] != 0]
        require(len(unique)==1 and sum(a==b for a,b in zip(unique[0],unique[0][2:]))==pairs,
                "two-step match count")
    require(census(4)==[256,512,1024], "complete order-four input census")
    print("the long-pair invariant is +4 for the first and -4 for the second")
    print("the first has 2 matching pairs two places apart; the second has 1")
    a,b = matrix(FIRST),matrix(SECOND)
    n = 36
    for h in (a,b):
        require(all(sum(a*b for a,b in zip(h[i],h[j])) == (36 if i==j else 0)
                    for i,j in product(range(n), repeat=2)), "full Hadamard Gram identity")
    permutation = (2,1,3,0)
    row_shifts = (6,2,2,2)
    col_shifts = (4,0,0,0)
    signs = (1,-1,-1,1)
    def permute(i, shifts):
        u,x = divmod(i,9)
        return 9*permutation[u] + (5*x+shifts[u])%9
    r,c = ([permute(i,shifts) for i in range(n)] for shifts in (row_shifts,col_shifts))
    require(sorted(r)==sorted(c)==list(range(n)), "index permutations")
    require(all(a[i][j]==signs[i//9]*signs[j//9]*b[r[i]][c[j]]
                for i,j in product(range(n),repeat=2)), "signed Hadamard matrix equivalence")
    print("both order-36 Hadamard matrices have Gram matrix 36 times the identity")
    print("all 1296 matrix entries match after signed row and column permutations")
    family_examples()


doubling_BLOCK = ((1,2,3,4), (-2,1,-4,3), (-3,4,1,-2), (-4,-3,2,1))



def doubling_need(value, message):
    if not value:
        raise ValueError(message)



@cache
def doubling_reverse(length, word):
    return sum(((word >> j) & 1) << (length - 1 - j) for j in range(length))



@cache
def doubling_correlations(length, word):
    return tuple(length - h - 2 * ((word ^ (word >> h)) & ((1 << (length - h)) - 1)).bit_count()
                 for h in range(1, length + 1))



def doubling_golay_seeds(k):
    by_lag = defaultdict(list)
    for word in range(1 << k):
        by_lag[doubling_correlations(k, word)].append(word)
    return [(e, f) for vector, words in by_lag.items() for e in words
            for f in by_lag.get(tuple(-v for v in vector), ())]



def doubling_alternate(k):
    return sum(1 << j for j in range(1, k, 2))



def doubling_base_check(n, w):
    rows = [doubling_correlations(n + (j < 2), word) for j, word in enumerate(w)]
    doubling_need(all(sum(row[h] for row in rows if h < len(row)) == 0 for h in range(n)),
         "aperiodic base identity")



def doubling_construction(k, e, f):
    n = 2 * k
    full = (1 << n) - 1
    half = (1 << k) - 1
    p = sum(((e >> i) & 1) << (2 * i) | ((f >> i) & 1) << (2 * i + 1)
            for i in range(k))
    rp = doubling_reverse(n, p)
    tq = rp ^ full
    q = tq ^ doubling_alternate(n)
    # Written in the order long A,B and short C,D; the initial and final signs r are +.
    source = (p << 1, tq, q, p ^ doubling_alternate(n))
    l = e | ((doubling_reverse(k, f) ^ half) << k)
    s = f | (doubling_reverse(k, e) << k)
    # Change the first short sign to put the crossed permutation in the even subgroup.
    target = (l, (f | ((doubling_reverse(k, e) ^ half) << k)) << 1,
              s ^ full, doubling_reverse(n, s))
    return source, target



def doubling_packed(n, w):
    a, b, c, d = w
    mask = (1 << n) - 1
    return (a | c << (n+1), a | (c ^ mask) << (n+1),
            b | d << (n+1), b | (d ^ mask) << (n+1))



def doubling_matrix_entry(m, words, i, j):
    u, x = divmod(i, m)
    v, y = divmod(j, m)
    label = doubling_BLOCK[u][v]
    t = y - x if u == v else ((-1-x-y) if u == 0 or v == 0 else 1+x+y)
    return ((words[abs(label)-1] >> (t % m)) & 1) ^ (label < 0)



def doubling_maps(n, second_target):
    if second_target:
        offsets=(n,n,-2,-1)
        return ((3,2,1,0),(-2,)*4,offsets,(0,0,1,1),
                (3,2,1,0),(-2,)*4,tuple(b-1 for b in offsets),(0,0,1,1))
    return ((0,2,3,1),(2,2,-2,-2),(0,n,n-1,2*n-1),(0,1,1,0),
            (2,0,1,3),(-2,-2,2,2),(n-1,2*n,1,n+2),(0,0,0,0))



def doubling_symbolic_blocks(second_target):
    def coord(u,v,x,y):
        return y-x if u==v else ((-1-x-y) if u==0 or v==0 else 1+x+y)
    for u in range(4):
        for v in range(4):
            row_perm,row_slope,_,row_sign,col_perm,col_slope,_,col_sign = doubling_maps(0,second_target)
            i,j = row_perm[u],col_perm[v]
            index = abs(doubling_BLOCK[u][v])-1
            slots=(0,1,2,3) if second_target else (2,0,1,3)
            mult=(-2,2,2,-2) if second_target else (2,2,2,2)
            doubling_need(abs(doubling_BLOCK[i][j])-1 == slots[index], "symbolic slot")
            doubling_need(((doubling_BLOCK[u][v]<0) ^ (doubling_BLOCK[i][j]<0)) == (row_sign[u]^col_sign[v]), "symbolic signs")
            def error(n,x,y):
                _,_,rr,_,_,_,cc,_=doubling_maps(n,second_target)
                r = row_slope[u]*x + rr[u]
                c = col_slope[v]*y + cc[v]
                offsets=(-1,1,n,n) if second_target else (n+1,1,0,n)
                return coord(i,j,r,c)-mult[index]*coord(u,v,x,y)-offsets[index]
            # The error is affine-linear in three indeterminates. Check all
            # four coefficients to prove it is a fixed multiple of 2n+1.
            constant = error(0,0,0)
            doubling_need(error(0,1,0) == error(0,0,1) == constant, "symbolic coordinate slopes")
            doubling_need(error(1,0,0) == 3*constant, "symbolic multiple of 2n+1")



def doubling_signed_entries(n, first, second, second_target=False):
    m = 2*n + 1
    src, dst = doubling_packed(n, first), doubling_packed(n, second)
    rp,ra,rb,rs,cp,ca,cb,cs = doubling_maps(n,second_target)
    rows = [r*m + (a*x+b) % m for r,a,b in zip(rp,ra,rb)
            for x in range(m)]
    cols = [c*m + (a*y+b) % m for c,a,b in zip(cp,ca,cb)
            for y in range(m)]
    doubling_need(sorted(rows) == sorted(cols) == list(range(4*m)), "axis permutations")
    for i, r in enumerate(rows):
        for j, c in enumerate(cols):
            doubling_need(doubling_matrix_entry(m, dst, i, j) == (doubling_matrix_entry(m, src, r, c) ^ rs[i//m] ^ cs[j//m]),
                 "signed matrix entries")



def doubling_neighbors(n, w):
    a,b,c,d = w
    yield b,a,c,d
    yield a,b,d,c
    mask = 0
    for i in range(n//2):
        j=n-1-i
        if (c>>i ^ c>>j)&1 and (c>>i ^ d>>i)&1 and (c>>j ^ d>>j)&1:
            mask |= (1<<i) | (1<<j)
    yield a,b,c^mask,d^mask
    alt = doubling_alternate(n)
    yield a^alt,b^alt,c^alt,d^alt
    for i in range(4):
        k = n + (i < 2)
        yield w[:i] + (w[i] ^ ((1<<k)-1),) + w[i+1:]
        yield w[:i] + (doubling_reverse(k,w[i]),) + w[i+1:]



def doubling_input_classes(n, jobs):
    waiting = {w for pair in jobs for w in pair}
    labels = {}
    size = 0
    while waiting:
        w = next(iter(waiting))
        seen = {w}
        pending = [w]
        while pending:
            for x in doubling_neighbors(n, pending.pop()):
                if x not in seen:
                    pending.append(x)
                    seen.add(x)
        for w in seen & waiting:
            labels[w] = size
        waiting -= seen
        size += 1
    return [(labels[x],labels[y]) for x,y in jobs]



def doubling_main(k):
    n = 2*k
    seeds = doubling_golay_seeds(k)
    jobs=[]
    for e,f in seeds:
        if f in (e^doubling_alternate(k), e^doubling_alternate(k)^((1<<k)-1)):
            continue
        source,target = doubling_construction(k,e,f)
        doubling_base_check(n, source)
        doubling_base_check(n, target)
        jobs.append((source,target))
    for e,f in seeds:
        if f not in (e^doubling_alternate(k), e^doubling_alternate(k)^((1<<k)-1)):
            break
    first,second=doubling_construction(k,e,f)
    _,third=doubling_construction(k,e,f^((1<<k)-1))
    third=third[:2]+(third[2]^((1<<n)-1),third[3])
    doubling_base_check(n,third)
    doubling_signed_entries(n,first,second)
    doubling_signed_entries(n,first,third,True)
    triple = doubling_input_classes(n,[(first,second),(first,third)])
    doubling_need(len({index for pair in triple for index in pair}) == 3, "three inequivalent inputs on one matrix")
    labels = doubling_input_classes(n, jobs)
    origins,ends = map(set,zip(*labels))
    edges = {tuple(sorted(edge)) for edge in labels}
    doubling_need(origins.isdisjoint(ends), "exceptional versus ordinary target class")
    doubling_need(len(jobs) == len(seeds)-2*len(doubling_golay_seeds(k//2)), "good seed count")
    doubling_need(2*len(edges) == 4*len(origins) == len(jobs), "distinct unordered edge count")
    adj = defaultdict(set)
    for a,b in labels:
        adj[a].add(b)
        adj[b].add(a)
    for u in origins:
        doubling_need(len(adj[u]) == 2, "two target classes")
        a,b = adj[u]
        doubling_need(adj[a] == adj[b] and len(adj[a]) == 2, "complete bipartite components")
    print(f"k={k}, n={n}: {len(jobs)} good Golay seeds, {len(origins)} exceptional source classes, "
          f"{len(ends)} target classes, {len(edges)} additional unordered pairs; "
          f"one matrix shared by 3 inequivalent inputs, {2*(8*n+4)**2} signed entries checked")

order68_WORDS=((222,288,58,58),(12,352,172,202),(58,314,144,144),(106,404,159,96))



order68_MAPS=(
    (((2,6,13),(3,10,4),(0,15,13),(1,1,4)),6,((0,2,4),(1,14,13),(2,10,4),(3,6,13)),10),
    (((0,1,1),(3,16,16),(1,0,1),(2,16,16)),6,((1,7,16),(2,8,1),(0,8,16),(3,8,1)),10),
    (((2,6,13),(1,6,13),(3,6,13),(0,6,13)),12,((2,6,13),(1,6,13),(3,6,13),(0,6,13)),12),
)



def order68_need(condition,message):
    if not condition:
        raise ValueError(message)



@cache
def order68_ac(n,w):
    return tuple(n-h-2*((w^(w>>h)) & ((1<<(n-h))-1)).bit_count() for h in range(1,n+1))



@cache
def order68_reverse(n,w):
    return sum((w>>i&1)<<(n-i-1) for i in range(n))



def order68_long_class(n,w):
    p,q=(order68_ac(n+1,v) for v in w[:2])
    return min(tuple(sorted((p,q))),tuple(sorted(tuple((-1)**h*v for h,v in enumerate(Vector,1))
               for Vector in (p,q))))



def order68_matrix(n,w):
    m=2*n+1
    a,b,c,d=w
    full=(1<<n)-1
    z=(a|(c<<(n+1)),a|((c^full)<<(n+1)),b|(d<<(n+1)),b|((d^full)<<(n+1)))
    rows=[]
    blocks=((1,2,3,4),(-2,1,-4,3),(-3,4,1,-2),(-4,-3,2,1))
    for i in range(4*m):
        u,x=divmod(i,m)
        row=0
        for j in range(4*m):
            v,y=divmod(j,m)
            slot=blocks[u][v]
            t=y-x if u==v else (-1-x-y if 0 in (u,v) else 1+x+y)
            row|=(((z[abs(slot)-1]>>(t%m))&1)^(slot<0))<<j
        rows.append(row)
    return rows



def order68_example():
    n=8
    order68_need(len({order68_long_class(n,w) for w in order68_WORDS})==4,"four input signatures")
    matrices=[]
    for a,b,c,d in order68_WORDS:
        lag=[order68_ac(n+1,a),order68_ac(n+1,b),order68_ac(n,c)+(0,),order68_ac(n,d)+(0,)]
        order68_need(all(sum(coeff)==0 for coeff in zip(*lag)),"base identities")
        h=order68_matrix(8,(a,b,c,d))
        order68_need(all((p^q).bit_count()==34 for p,q in combinations(h,2)),"Hadamard Gram identity")
        matrices.append(h)
    for target,(row,rs,col,cs) in zip(matrices[1:],order68_MAPS):
        def permutation(entries):
            return [17*b+(offset+t*i)%17 for b,offset,t in entries for i in range(17)]
        r,c=map(permutation,(row,col))
        order68_need(sorted(r)==sorted(c)==list(range(68)),"signed permutations are bijections")
        for i,j in product(range(68),repeat=2):
            flips=((rs>>(i//17))^(cs>>(j//17)))&1
            order68_need(((matrices[0][i]>>j ^ target[r[i]]>>c[j])&1)==flips,"signed entry")
    print("4 input signatures at one order-68 matrix; 3 signed maps, 13,872 entries checked")



def order68_normalized(n):
    # Every word starts with +. The two equal-length pairs can be swapped
    # simultaneously to order the distinct long words, costing one further factor two.
    groups=defaultdict(list)
    for c,d in product(range(0,1<<n,2),repeat=2):
        groups[tuple(-x-y for x,y in zip(order68_ac(n,c),order68_ac(n,d)))+(0,)].append((c,d))
    for a,b in combinations(range(0,1<<(n+1),2),2):
        key=tuple(x+y for x,y in zip(order68_ac(n+1,a),order68_ac(n+1,b)))
        for c,d in groups.get(key,()):
            yield a,b,c,d



def order68_moves(n,w):
    a,b,c,d=w
    yield b,a,c,d
    yield a,b,d,c
    mask=0
    for i in range(n//2):
        j=n-1-i
        if (c>>i^c>>j)&1 and (c>>i^d>>i)&1 and (c>>j^d>>j)&1:
            mask|=(1<<i)|(1<<j)
    yield a,b,c^mask,d^mask
    lengths=(n+1,n+1,n,n)
    yield tuple(v^sum(1<<h for h in range(1,m,2)) for v,m in zip(w,lengths))
    for i,m in enumerate(lengths):
        yield w[:i]+(w[i]^((1<<m)-1),)+w[i+1:]
        yield w[:i]+(order68_reverse(m,w[i]),)+w[i+1:]



def order68_inputs(n):
    reps=list(order68_normalized(n))
    todo=set(reps)
    labels={}
    count=0
    while todo:
        initial=min(todo)
        orbit={initial}
        frontier=[initial]
        while frontier:
            for x in order68_moves(n,frontier.pop()):
                if x not in orbit:
                    orbit.add(x)
                    frontier.append(x)
        for x in todo & orbit:
            labels[x]=count
        todo-=orbit
        count+=1
    print(f"n={n}: {32*len(reps)} actual inputs, {len(reps)} normalized, {count} input classes",
          flush=True)
    order68_need((len(reps),count)=={8:(1120,27),10:(7136,98)}[n],"source census")
    short=(1<<n)-1
    for a,b,c,d in reps:
        label=labels[a,b,c,d]
        yield label,(a,b,c,d)
        yield label,(a,b,c^short,d)



@cache
def fiber_planes68():
    """One byte lane per unordered row pair; low bits mark row incidences."""
    pairs=list(combinations(range(68),2))
    incidence=[0]*68
    for lane,(i,j) in enumerate(pairs):
        flag=1<<(8*lane)
        incidence[i]|=flag
        incidence[j]|=flag
    table=[]
    for offset in range(0,68,8):
        choices=[0]
        for word in incidence[offset:offset+8]:
            choices.extend([x^word for x in choices])
        table.append(choices)
    return pairs,table,int.from_bytes(bytes([1])*len(pairs),"little")



def fiber_row_key(item):
    """Count product magnitudes four and twelve simultaneously at order 68."""
    label,w=item
    rows=order68_matrix(8,w)
    pairs,inc,one=fiber_planes68()
    high=128*one
    low=127*one
    clear_four=123*one
    c32,c28,c40=32*one,28*one,40*one
    cols=[sum(((row>>h)&1)<<i for i,row in enumerate(rows)) for h in range(68)]
    planes=[reduce(xor,(tab[b] for tab,b in zip(inc,col.to_bytes(9,"little")))) for col in cols]
    tables=[]
    for start in range(0,68,8):
        chunk=planes[start:start+8]
        choices=[sum(chunk)]
        for plane in chunk:
            # For a one in the query flip every bit in this column: the lane's
            # previous weight increases by 1 or decreases by 1.
            delta=one-2*plane
            choices.extend([x+delta for x in choices])
        tables.append(choices)
    t0,t1,t2,t3,t4,t5,t6,t7,t8=tables
    count4=count12=0
    size=len(pairs)
    for i,j in pairs:
        a,b,c,d,e,f,g,h,k=(rows[i]^rows[j]).to_bytes(9,"little")
        dist=t0[a]+t1[b]+t2[c]+t3[d]+t4[e]+t5[f]+t6[g]+t7[h]+t8[k]
        # Adding 127 sets the lane's high bit iff the low seven bits are nonzero.
        # The addition operates independently since every addend stays below 256.
        count4+=size-((((dist&clear_four)^c32)+low)&high).bit_count()
        count12+=2*size-(((dist^c28)+low)&high).bit_count()-(((dist^c40)+low)&high).bit_count()
    order68_need(count4%6==count12%6==0,"six ordered row-pair partitions")
    return label,w,(count4//6,count12//6)



def fiber_records(workers=1):
    """Yield (T1–T5 source class, four masks, (magnitude-4 count, magnitude-12 count))."""
    records=list(order68_inputs(8))
    if workers==1:
        yield from map(fiber_row_key,records)
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            yield from pool.map(fiber_row_key,records,chunksize=16)



def multiplicity_triple_examples():
    doubling_symbolic_blocks(False)
    doubling_symbolic_blocks(True)
    for k in (4,8,10):
        doubling_main(k)


def neg(word):
    return tuple(-x for x in word)


def corr(word, lag):
    return sum(a * b for a, b in zip(word, word[lag:]))


def double(a, c):
    return a + c, a + neg(c)


def encode(word):
    return sum((c == -1) << i for i, c in enumerate(word))


def slots(n):
    """For each source slot: target slot, sign, slope, offset."""
    return (
        ((0, 1, 1, 0), (1, 1, 1, 0), (2, 1, 1, 0), (3, 1, 1, 0)),
        ((2, -1, -4, n), (3, -1, 4, n), (0, 1, -4, 0), (1, 1, 4, 0)),
        ((1, 1, 1, n), (2, -1, 1, n), (0, 1, 1, n), (3, -1, 1, n)),
        ((0, 1, -4, 0), (3, 1, 4, 0), (1, 1, 4, 0), (2, 1, -4, 0)),
    )


COEFFICIENT = ((1, 1, 1, 1), (-1, 1, -1, 1), (-1, 1, 1, -1), (-1, -1, 1, 1))


def arguments(i, j):
    return (-1, 1, 0) if i == j else ((-1, -1, -1) if 0 in (i, j) else (1, 1, 1))


def matrix_certificates(n):
    """Source block -> target block, slope, offset and sign."""
    h = Fraction(1, 2)
    return (
        (((2, 3, 0, 1), (-4, 4, -4, 4), (-5*h, 3*h, -2, 1), (1, -1, -1, 1)),
         ((0, 1, 2, 3), (4, -4, 4, -4), (2, -3, 3*h, -5*h), (1, -1, 1, -1))),
        (((0, 3, 1, 2), (1, -1, 1, -1), (1, -1, 0, -1), (1, -1, -1, 1)),
         ((1, 2, 0, 3), (-1, 1, -1, 1), (n-1, n, n, n), (1, -1, 1, -1))),
        (((2, 1, 3, 0), (-4,)*4, (n-2,)*4, (1, 1, -1, -1)),)*2,
    )


def symbolic_blocks():
    # 2*n+1 vanishes modulo the group order. All coefficients here are dyadic.
    n = -Fraction(1, 2)
    for number, (rows, cols) in enumerate(matrix_certificates(n), 1):
        for i, j in product(range(4), repeat=2):
            u, v = rows[0][i], cols[0][j]
            sc, tc = arguments(i, j), arguments(u, v)
            slot, sign, mult, offset = slots(n)[number][i ^ j]
            require(slot == u ^ v, "block slot")
            require(COEFFICIENT[i][j] * sign ==
                    rows[3][i] * cols[3][j] * COEFFICIENT[u][v], "block sign")
            require((sc[0]*mult, sc[1]*mult, sc[2]*mult+offset) ==
                    (tc[0]*rows[1][i], tc[1]*cols[1][j],
                     tc[0]*rows[2][i] + tc[1]*cols[2][j] + tc[2]), "block argument")


def construct(a, c, full=True):
    k = len(a)
    n, m = 4*k, 8*k+1
    p = a + a + c + neg(c)
    q = neg(c[::-1])*2 + a[::-1] + neg(a[::-1])
    w = ((1,)+p+q, (1,)+p+neg(q), (1,)+neg(p)+q, (1,)+neg(p)+neg(q))
    bases = []
    for plan in slots(n):
        images = [None]*4
        for i, (j, sign, slope, offset) in enumerate(plan):
            inv = pow(slope, -1, m)
            images[j] = tuple(sign*w[i][inv*(t-offset) % m] for t in range(m))
        first, second, third, fourth = images
        require(first[:n+1] == second[:n+1] and first[n+1:] == neg(second[n+1:]), "first pair")
        require(third[:n+1] == fourth[:n+1] and third[n+1:] == neg(fourth[n+1:]), "second pair")
        base = (first[:n+1], third[:n+1], first[n+1:], third[n+1:])
        if full:
            for t in range(1, n+1):
                require(sum(corr(word, t) for word in base) == 0, "input autocorrelations")
        bases.append(base)
    return bases


def fingerprint(base):
    a, b, _, _ = base
    n = len(a)-1

    def delta(t):
        return corr(a, t)-corr(b, t)

    def total(t):
        return corr(a, t)+corr(b, t)

    return delta(n)*delta(n-1)*total(n-1), total(n-1)*total(n-3)


def all_lag_fingerprint(base):
    a, b, _, _ = base
    return min(
        tuple((e*d**t*(corr(a,t)-corr(b,t)), d**t*(corr(a,t)+corr(b,t)))
              for t in range(1, len(a))) for e, d in product((1, -1), repeat=2)
    )


EVEN = ((8, 4), (-8, -4), (-8, 4), (8, -4))
ODD = ((-8, 4), (-8, -4), (8, 4), (8, -4))


def endpoint_dependence():
    """Check source-index formulas symbolically by sampling their affine coefficients.

    A coefficient pair (b,c) means b*k+c. After reducing the coefficient of k
    modulo eight, the remaining constant is at most four in absolute value.
    Every resulting letter belongs to a fixed side of a fixed k-block for k>=8.
    """
    for plan in slots(4):
        for _, _, slope, h in plan:
            for D, c in [(0, t) for t in range(4)] + [(1, -t) for t in range(4)]:
                H = h//4
                if slope == 1:
                    b, constant = 4*(D-H), c
                else:
                    sign = 1 if slope == 4 else -1
                    b, constant = sign*(D-H-2*c), 0
                turns, r = divmod(b, 8)
                residue = constant-turns
                require(-7 <= b <= 7 and abs(residue) <= 4, "endpoint neighborhood")
                for k in (8, 16, 33):
                    m = 8*k+1
                    expect = (pow(slope, -1, m)*(4*(D-H)*k+c)) % m
                    require(expect == (r*k+residue) % m, "position identity")


def fourfold_powers_of_two():
    symbolic_blocks()
    endpoint_dependence()
    w = construct((-1, -1), (1, -1))
    require([tuple(map(encode, x)) for x in w] ==
            [(222, 288, 58, 58), (12, 352, 172, 202), (58, 314, 144, 144), (106, 404, 159, 96)],
            "order 68")
    require(len(set(map(all_lag_fingerprint, w))) == 4, "order 68 separation")
    print("the 48 symbolic block identities give three signed equivalences to one matrix")
    print("order 68 reproduces the four Lean-verified base sequences")
    a = c = (1,)
    for j in range(11):
        k = len(a)
        if j >= 2:
            bases = construct(a, c, full=k <= 64)
            signatures = tuple(map(fingerprint, bases))
            expected = ODD if j % 2 else EVEN
            require(signatures == expected and len(set(signatures)) == 4, "distinct fingerprints")
            if j in (4, 5):
                print(f"k={k} gives invariant pairs {signatures}")
            if j >= 4:
                aa, cc = double(*double(a, c))
                for old, new in ((a, aa), (c, cc)):
                    require(old[:6] == new[:6] and old[-6:] == new[-6:], "two-step boundary")
        a, c = double(a, c)
    print("four distinct classes verified at every power-of-two base index from 8 through 4096")


BLOCK = ((1,2,3,4),(-2,1,-4,3),(-3,4,1,-2),(-4,-3,2,1))
FOUR = range(4)


def geometry(i, j):
    if i == j:
        return -1, 1, 0
    if i == 0 or j == 0:
        return -1, -1, -1
    return 1, 1, 1


def build_templates():
    """All block permutations inducing a single permutation of the four labels."""
    templates = defaultdict(list)
    for rows, cols in product(permutations(FOUR), repeat=2):
        labels = tuple(rows[0] ^ cols[l] for l in FOUR)
        if any(rows[i] ^ cols[j] != labels[i ^ j] for i in FOUR for j in FOUR):
            continue
        for flips in product((1, -1), repeat=4):
            slopes = {}
            for i,j in product(FOUR,repeat=2):
                a,b,_ = geometry(i,j)
                c,d,_ = geometry(rows[i],cols[j])
                s = flips[i ^ j]
                slopes[i,j] = a*c*s,b*d*s
            row = tuple(slopes[i,0][0] for i in FOUR)
            col = tuple(slopes[0,j][1] for j in FOUR)
            if all(slopes[i,j] == (row[i],col[j]) for i in FOUR for j in FOUR):
                templates[labels,flips].append((rows,cols,row,col))
    return templates


TEMPLATES = build_templates()


def packed(n, words):
    a,b,c,d = words
    tail = (1 << n)-1
    return (a|(c<<(n+1)), a|((c^tail)<<(n+1)), b|(d<<(n+1)), b|((d^tail)<<(n+1)))


@lru_cache(maxsize=4096)
def orbit(m, word, unit):
    lookup = defaultdict(list)
    all_bits = (1 << m)-1
    for flip in (1,-1):
        for shift in range(m):
            x = sum(((word >> ((unit*flip*i+shift) % m)) & 1) << i for i in range(m))
            lookup[x].append((flip,shift,0))
            lookup[x^all_bits].append((flip,shift,1))
    return lookup


def build_isometry(m, unit, wordsigns, shifts, flips, template):
    rows,cols,row_slopes,col_slopes = template
    values = {}
    signs = {}
    for i,j in product(FOUR,repeat=2):
        l = i ^ j
        a,b,c = geometry(rows[i],cols[j])
        values[i,j] = (a,b,unit*flips[l]*geometry(i,j)[2]+shifts[l]-c)
        signs[i,j] = wordsigns[l] ^ (BLOCK[rows[i]][cols[j]] < 0) ^ (BLOCK[i][j] < 0)
    rs = tuple(signs[i,0] for i in FOUR)
    cs = tuple(signs[0,j]^rs[0] for j in FOUR)
    if any(signs[i,j] != rs[i]^cs[j] for i in FOUR for j in FOUR):
        return None
    for anchor in range(m):
        col_offsets = [((v-a*anchor)*b) % m for a,b,v in (values[0,j] for j in FOUR)]
        row_offsets = [((v-b*col_offsets[0])*a) % m for a,b,v in (values[i,0] for i in FOUR)]
        if all((a*row_offsets[i]+b*col_offsets[j]-v)%m == 0
               for (i,j),(a,b,v) in values.items()):
            rp = [rows[i]*m+(unit*row_slopes[i]*x+row_offsets[i])%m for i,x in product(FOUR,range(m))]
            cp = [cols[j]*m+(unit*col_slopes[j]*x+col_offsets[j])%m for j,x in product(FOUR,range(m))]
            return rp,rs,cp,cs
    return None


def entry(m, words, i, j):
    u,x = divmod(i,m)
    v,y = divmod(j,m)
    a,b,c = geometry(u,v)
    return (words[u^v] >> ((a*x+b*y+c)%m) & 1) ^ (BLOCK[u][v] < 0)


def verify(m, target, source, cert):
    rp,rs,cp,cs = cert
    if sorted(rp) != list(range(4*m)) or sorted(cp) != list(range(4*m)):
        raise ValueError("axis maps are not permutations")
    for i,j in product(range(4*m),repeat=2):
        if entry(m,target,i,j) != entry(m,source,rp[i],cp[j]) ^ rs[i//m] ^ cs[j//m]:
            raise ValueError("signed entry mismatch")


def match(m, target, source):
    for unit in range(1,m//2+1):
        if gcd(m,unit) != 1:
            continue
        lookups = [orbit(m,word,unit) for word in source]
        possible = [[j for j in FOUR if w in lookups[j]] for w in target]
        for labels in product(*possible):
            if len(set(labels)) != 4:
                continue
            for choices in product(*(lookups[j][w] for j,w in zip(labels,target))):
                flips,shifts,word_signs = zip(*choices)
                for template in TEMPLATES[labels,flips]:
                    cert = build_isometry(m,unit,word_signs,shifts,flips,template)
                    if cert is not None:
                        verify(m,target,source,cert)
                        return True
    return False


def boundary_need(condition, label):
    if not condition:
        raise ArithmeticError(label)


def boundary_neg(word):
    return tuple(-x for x in word)


def boundary_plans(n):
    # Old slot i maps to (new slot, sign, slope, offset).
    return (
        tuple((i, 1, 1, 0) for i in range(4)),
        ((2,-1,-4,n), (3,-1,4,n), (0,1,-4,0), (1,1,4,0)),
        ((1,1,1,n), (2,-1,1,n), (0,1,1,n), (3,-1,1,n)),
        ((0,1,-4,0), (3,1,4,0), (1,1,4,0), (2,1,-4,0)),
    )


def boundary_block_checks():
    # Evaluating n at -1/2 in the dyadic rationals proves each affine
    # identity modulo 2n+1 at every actual n. The axis slopes are units.
    half = Fraction(1, 2)
    n = -half
    signs = ((1,1,1,1), (-1,1,-1,1), (-1,1,1,-1), (-1,-1,1,1))
    last = ((2,1,3,0), (-4,)*4, (n-2,)*4, (1,1,-1,-1))
    maps = (
        (((2,3,0,1), (-4,4,-4,4), (-5*half,3*half,-2,1), (1,-1,-1,1)),
         ((0,1,2,3), (4,-4,4,-4), (2,-3,3*half,-5*half), (1,-1,1,-1))),
        (((0,3,1,2), (1,-1,1,-1), (1,-1,0,-1), (1,-1,-1,1)),
         ((1,2,0,3), (-1,1,-1,1), (n-1,n,n,n), (1,-1,1,-1))),
        (last, last),
    )

    def argument(i, j):
        if i == j:
            return -1, 1, 0
        return (-1,-1,-1) if i == 0 or j == 0 else (1,1,1)

    for plan, (rows, cols) in zip(boundary_plans(n)[1:], maps):
        for axis in (rows, cols):
            boundary_need(sorted(axis[0]) == list(range(4)) and
                          all(abs(v) in (1, 4) for v in axis[1]) and
                          all(abs(e) == 1 for e in axis[3]), "signed axis permutation")
        for i, j in product(range(4), repeat=2):
            u, v = rows[0][i], cols[0][j]
            target, sign, slope, offset = plan[i ^ j]
            sx, sy, st = argument(i, j)
            tx, ty, tt = argument(u, v)
            boundary_need(target == u ^ v and
                          signs[i][j]*sign == rows[3][i]*cols[3][j]*signs[u][v],
                          "matrix slot or coefficient")
            boundary_need((slope*sx, slope*sy, slope*st + offset) ==
                          (tx*rows[1][i], ty*cols[1][j], tx*rows[2][i] + ty*cols[2][j] + tt),
                          "matrix coordinate")


def boundary_templates():
    # Labels 1..8 and 9..16 denote ordered rims of A,C; 17 is the + marker.
    # The source blocks (after the marker) encode AAC(-C), (-RC)(-RC)(RA)(-RA).
    blocks = ((0,1,False),(0,1,False),(8,1,False),(8,-1,False),
              (8,-1,True),(8,-1,True),(0,1,True),(0,-1,True))

    def source_label(slot, b, c):
        # Reduce bk+c modulo 8k+1. The remaining offset is smaller than k
        # for k>=8. Zero is the marker. The 8 blocks begin at positions rk+1.
        turns, r = divmod(b, 8)
        offset = c - turns
        boundary_need(abs(offset) <= 4, "symbolic residue bound")
        if r == 0 and offset == 0:
            return 17
        if offset > 0:
            block, index = r, offset - 1
        else:
            block = (r-1) % 8
            from_end = -offset - int(r == 0)
            index = 7-from_end
            boundary_need(0 <= from_end < 4, "right endpoint")
        base, sign, rev = blocks[block]
        if (slot & (2 if block < 4 else 1)) != 0:
            sign *= -1
        return sign * (base + 1 + (7-index if rev else index))

    def row(slot, sign, slope, offset_in_k):
        labels = []
        for d, c in ((0,0),(0,1),(0,2),(0,3),(4,-3),(4,-2),(4,-1),(4,0)):
            diff = d-offset_in_k
            if slope == 1:
                b, t = diff, c
            else:
                # 4 inverse = -2k. For diff divisible by 4, the old
                # coordinate is sgn(slope)*(diff/4-2c)k modulo 8k+1.
                boundary_need(diff % 4 == 0 and abs(slope) == 4, "four-step inverse")
                b, t = (1 if slope > 0 else -1)*(diff//4 - 2*c), 0
            labels.append(sign * source_label(slot, b, t))
        return tuple(labels)

    result = []
    for plan in boundary_plans(4):
        lookup = {j: (i, sign, slope, h) for i, (j, sign, slope, h) in enumerate(plan)}
        result.append(tuple(row(*lookup[j]) for j in (0,2)))
    return tuple(result)


def boundary_correlations(rim):
    return tuple(sum(rim[i]*rim[7-j+i] for i in range(j+1)) for j in range(4))


def boundary_signature(first, second):
    # Independent sign changes and reversal of either long word leave its
    # autocorrelations unchanged. Exchange and simultaneous alternation give
    # the two signs below; the fifth base move acts only on the short words.
    return min(tuple((exchange * (parity**j) * (x-y), (parity**j) * (x+y))
                     for j, (x,y) in enumerate(zip(first, second)))
               for exchange, parity in product((-1,1), repeat=2))


def boundary_four(templates, a, c):
    values = (0,) + a + c + (1,)
    def correlations(labels):
        rim = tuple(values[abs(t)] if t>0 else -values[-t] for t in labels)
        return boundary_correlations(rim)
    return len({boundary_signature(correlations(left), correlations(right))
                for left, right in templates}) == 4


def boundary_orientations(a, c):
    for alternating in (False, True):
        def variants(w):
            if alternating:
                w = tuple(x if i%2 == 0 else -x for i,x in enumerate(w))
            return (w, w[::-1], boundary_neg(w), boundary_neg(w[::-1]))
        for left, right in product(variants(a), variants(c)):
            yield left, right
            yield right, left


def boundary_corr(w, h):
    return sum(x*y for x,y in zip(w, w[h:]))


def boundary_golay(a, c):
    return all(boundary_corr(a,h) + boundary_corr(c,h) == 0 for h in range(1, len(a)))


def boundary_actual(templates, a, c):
    """Check all four complete base inputs and compare actual rims to the symbolic table."""
    k, n, m = len(a), 4*len(a), 8*len(a)+1
    boundary_need(len(c) == k and boundary_golay(a,c), "non-Golay input")
    p = a+a+c+boundary_neg(c)
    q = boundary_neg(c[::-1])*2 + a[::-1] + boundary_neg(a[::-1])
    packed = tuple((1,) + left + right for left in (p,boundary_neg(p)) for right in (q,boundary_neg(q)))
    codes = set()
    rim = lambda w: w[:4]+w[-4:]
    labels = (0,) + rim(a) + rim(c) + (1,)
    for table, plan in zip(templates, boundary_plans(n)):
        image = [None]*4
        for i,(j,e,v,h) in enumerate(plan):
            image[j] = tuple(e*packed[i][pow(v,-1,m)*(t-h)%m] for t in range(m))
        first, second, third, fourth = image
        for x,y in ((first,second),(third,fourth)):
            boundary_need(x[:n+1] == y[:n+1] and x[n+1:] == boundary_neg(y[n+1:]), "packing")
        base = (first[:n+1],third[:n+1],first[n+1:],third[n+1:])
        boundary_need(all(sum(boundary_corr(w,h) for w in base) == 0 for h in range(1,n+1)),
                      "aperiodic base correlations")
        if k >= 4:
            for actual, formal in zip(base[:2], table):
                boundary_need(rim(actual) == tuple(labels[t] if t>0 else -labels[-t] for t in formal),
                              "symbolic rim and complete actual source")
        tails = [tuple(boundary_corr(w,n-j) for j in range(n if k == 2 else 4)) for w in base[:2]]
        codes.add(boundary_signature(*tails))
    return len(codes) == 4


def fourfold_boundary_certificate():
    boundary_block_checks()
    templates = boundary_templates()
    words = tuple(product((-1,1), repeat=8))
    lags = {w: boundary_correlations(w) for w in words}
    possible = {(a,c) for a,c in product(words, repeat=2) if lags[a] == boundary_neg(lags[c])}
    good = {p for p in possible if boundary_four(templates,*p)}
    unseen = possible.copy()
    count = 0
    while unseen:
        pair = min(unseen)
        orbit = set(boundary_orientations(*pair))
        boundary_need(orbit <= unseen and bool(orbit & good), "uncovered or intersecting orbit")
        unseen.difference_update(orbit)
        count += 1
    boundary_need((len(possible), len(good), count) == (1408,1312,28), "boundary counts")
    print("of 65,536 boundary assignments, 1,408 pass the four Golay equations and 1,312 separate directly")
    print("all 28 admissible boundary orbits contain four distinct input signatures")

    for k, expected in ((2,8), (4,32), (6,0)):
        seeds = {p for p in product(product((-1,1),repeat=k), repeat=2) if boundary_golay(*p)}
        boundary_need(len(seeds)==expected, "complete short seed enumeration")
        if seeds:
            boundary_need(seeds == set(boundary_orientations(*min(seeds))), "short seed orbit")
            if k == 2:
                pair = ((-1,-1),(1,-1))
                boundary_need(pair in seeds and boundary_actual(templates,*pair), "eight-lag witness")
            else:
                boundary_need(any(boundary_actual(templates,*p) for p in sorted(seeds)), "four-letter seed")
    print("seed lengths 2, 4 and 6 have 8, 32 and 0 ordered Golay pairs; each nonempty orbit works")

    # Golay and Jauregui pairs recorded by Jedwab and Parker, J. Combin.
    # Designs, DOI 10.1002/jcd.20222, equations (9)-(11).
    examples = (("++--+++-+-","+++++-+--+"), ("++-+-+--++","++-+++++--"),
                ("++++-++--+-+-+--+-+++--+++","++++-++--+-+++++-+---++---"))
    for strings in examples:
        a,c = [tuple(1 if x=="+" else -1 for x in s) for s in strings]
        boundary_need(boundary_golay(a,c), "published pair")
        boundary_need(any(boundary_actual(templates,x,y) for x,y in boundary_orientations(a,c)),
                      "published seed orientation")
    print("both length-10 examples and the length-26 example give four inequivalent inputs each")


def classify_order68():
    groups = defaultdict(list)
    for label, words, counts in fiber_records(workers=4):
        groups[counts].append((label, words))
    distribution = Counter()
    matches = 0
    for members in groups.values():
        reference = packed(8, members[0][1])
        distribution[len({label for label, _ in members})] += 1
        for _, words in members[1:]:
            require(match(17, packed(8, words), reference), "missing signed isometry")
            matches += 1
    require(distribution == {1: 462, 2: 12, 3: 12, 4: 4} and matches == 1750,
            "order-68 classification")
    print("1750 signed isometries verified across 2240 representatives")
    print("490 order-68 matrix classes: 462 from one source class, 12 from two, 12 from three, 4 from four")


def interleave(*words):
    return tuple(a for column in zip(*words) for a in column)


def recover(a, c):
    p = a + a + c + neg(c)
    q = neg(c[::-1]) * 2 + a[::-1] + neg(a[::-1])
    return (
        p,
        interleave(neg(a[::-1]), c[::-1], neg(c), neg(a)),
        q[::-1],
        interleave(a[::-1], neg(c[::-1]), neg(c), neg(a)),
    )


def packed_long_rows(a, c, marker):
    n = 4 * len(a)
    m = 2 * n + 1
    p = a + a + c + neg(c)
    q = neg(c[::-1]) * 2 + a[::-1] + neg(a[::-1])
    raw = [marker + x + y for x in (p, neg(p)) for y in (q, neg(q))]
    result = []
    for plan in slots(n):
        long = {}
        for i, (j, sign, slope, offset) in enumerate(plan):
            if j not in (0, 2):
                continue
            inverse = pow(slope, -1, m)
            long[j] = tuple(sign * raw[i][inverse*(t-offset) % m] for t in range(n+1))
        result.append((long[0], long[2]))
    return result


def check_letters(a, c, marker):
    p, u, rq, v = recover(a, c)
    q = rq[::-1]
    expected = [(marker+p, marker+neg(p)), (marker+u, u[::-1]+neg(marker)),
                (q+marker, q+neg(marker)), (marker+v, marker+neg(v))]
    actual = packed_long_rows(a, c, marker)
    if actual != expected:
        raise ArithmeticError("a signed-letter identity failed")
    return actual


def canonical(word):
    return min(tuple(e * d**i * x for i,x in enumerate(word))
               for e in (1, -1) for d in (1, -1))


def all_golay(k):
    inverse = defaultdict(list)
    for mask in range(1 << k):
        word = tuple(1-2*((mask >> i) & 1) for i in range(k))
        values = tuple(corr(word, t) for t in range(1, k))
        inverse[values].append(word)
    for values, words in inverse.items():
        for a in words:
            for c in inverse.get(neg(values), ()):
                yield a,c


def small_path(w, path):
    """Apply the supplied short path of original input moves to a length-two seed's output."""
    for op in path:
        a,b,c,d = w
        if op == "ab":
            w = b,a,c,d
        elif op == "quad":
            where = tuple(i for i in range(8) if c[i]!=c[7-i] and c[i]!=d[i] and c[7-i]!=d[7-i])
            flip = lambda x: tuple(-v if i in where else v for i,v in enumerate(x))
            w = a,b,flip(c),flip(d)
        else:
            j = int(op[1])
            changed = w[j][::-1] if op[0] == "r" else neg(w[j])
            w = w[:j] + (changed,) + w[j+1:]
    return w


def check_ordered_seeds():
    for k in range(2, 65):
        a = tuple(range(1, k+1))
        c = tuple(range(k+1, 2*k+1))
        check_letters(a, c, (2*k+1,))
    print("every signed source letter matches the four formulas through seed length 64")
    for k, count in ((2, 8), (4, 32), (8, 192), (10, 128)):
        hist = defaultdict(int)
        for a,c in all_golay(k):
            words = recover(a, c)
            actual = check_letters(a, c, (1,))
            for w, (x, y) in zip(words, actual):
                if tuple(corr(x, t)-corr(y, t) for t in range(1, 4*k+1)) != tuple(2*h for h in w):
                    raise ArithmeticError("a full autocorrelation difference failed")
            hits = len(set(map(canonical, words)))
            if k == 2:
                classes = [canonical(w) for w in words]
                for s, t in combinations(range(4), 2):
                    same = a[1] == c[0] and s // 2 == t // 2
                    require((classes[s] == classes[t]) == same, "length-two sign criterion")
            if k==2 and hits==2:
                base = construct(a,c,False)
                if a[0]==a[1]:
                    p01 = ("r0","n0","n2","r3","ab")
                    p23 = ("r0","r1","n1","n2","ab","quad")
                else:
                    p01 = ("r1","n1","r3","n3")
                    p23 = ("r0","r1","n1","n3","quad")
                if small_path(base[0],p01)!=base[1] or small_path(base[2],p23)!=base[3]:
                    raise ArithmeticError("a length-two exception path failed")
            hist[hits] += 1
        if hist != ({2:4, 4:4} if k==2 else {4:count}):
            raise ArithmeticError((k,hist))
        print(f"k={k}: {count} ordered Golay seeds; {hist[4]} separate in the given orientation")
        if k == 2:
            print("four length-two seeds give four input classes; the other four give exactly two")


if __name__ == "__main__":
    check_smallest_counterexample()
    multiplicity_triple_examples()
    order68_example()
    fourfold_powers_of_two()
    fourfold_boundary_certificate()
    check_ordered_seeds()
    classify_order68()
