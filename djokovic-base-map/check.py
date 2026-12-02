"""An order-36 counterexample to Djokovic's Section 3 question (arXiv:1002.4008).

Run with Python 3.10 or later. A plus denotes +1 and a minus denotes -1.
The base-sequence equivalence operations are T1 through T5 of arXiv:1002.1414.
"""

from functools import cache
from itertools import combinations, product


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


def main():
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


if __name__ == "__main__":
    main()
