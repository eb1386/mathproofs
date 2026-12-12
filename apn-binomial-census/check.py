"""Independent census. Python 3.12 with numba. No C++ binary or data files needed.

Use literal pairs of edges, a different binary field model, and a set of
distinct quotient values. No primitive element, exponent logs or orbit
tables are needed. A missing witness aborts the check.
"""
from itertools import combinations
from math import gcd
from numba import njit


def polynomial_gcd(a,b):
    while b:
        if a.bit_length()<b.bit_length():
            a,b=b,a
            continue
        a ^= b << (a.bit_length()-b.bit_length())
        if a==0:
            return b
    return a


@njit
def mul(x,y,n,modulus):
    result=0
    while x:
        if x&1:
            result ^= y
        x >>= 1
        y <<= 1
        if y>>n:
            y ^= modulus
    return result


@njit
def power(x,k,n,modulus):
    result=1
    while k:
        if k&1:
            result=mul(result,x,n,modulus)
        k >>= 1
        x=mul(x,x,n,modulus)
    return result


def field(n):
    # A reducible degree-n polynomial would have an irreducible factor
    # of degree j <= n/2, hence a common factor with X^(2^j) + X.
    for modulus in range((2<<n)-1,1<<n,-2):
        t=2
        for i in range(1,n//2+1):
            t=mul(t,t,n,modulus)
            if polynomial_gcd(modulus,t^2)>1:
                break
        else:
            assert power(2,1<<n,n,modulus)==2
            return modulus
    raise ArithmeticError("no field")


def families(n,u,v,a,b):
    # Match the initial and displaced endpoints of the two edges.
    for m in (3,4):
        k,r=divmod(n,m)
        if r or k<3 or gcd(m,k)!=1:
            continue
        for x,y,z,w in ((u,v,a,b),(a,b,u,v)):
            if gcd(n,y-x)!=1:
                continue
            shift=(y-x)*k*k
            if {(x+shift)%n,(y-shift)%n}=={z,w}:
                yield m
                break


def supports(n):
    # Enumerate unordered pairs of integer masks. Every residual rotation
    # orbit has size n. Keep its lexicographically first pair of masks.
    edges=[(u,v,(1<<u)+(1<<v),min(v-u,n-v+u))
           for u,v in combinations(range(n),2)]
    full=retained=0
    mask=(1<<n)-1
    for (u,v,D,c),(a,b,E,f) in combinations(edges,2):
        if c==f or u==a or u==b or v==a or v==b or gcd(n,c,f)>1:
            continue
        full+=1
        A=min(D,E)
        # The least cyclic representative of either single edge is
        # 1+2^distance. Unequal distances decide the first edge uniquely.
        if A != 1+(1<<min(c,f)):
            continue
        retained+=1
        L=gcd(mask,E-D)
        ex=0
        for m in families(n,u,v,a,b):
            assert L==((1<<m)-1)*((1<<(n//m))-1)
            ex+=sum(gcd(j,(1<<m)-1)==1 for j in range(1,(1<<m)-1))
        yield u,v,a,b,L,ex
    assert retained*n==full, (n,retained,full)


@njit
def exclude(n,modulus,u,v,a,b,L,target):
    # The tag is the H-th power of a slope ratio. An exact lower bound
    # for the number of different tags suffices by the positive BCL theorem.
    if L==1:
        return 1
    M=(1<<n)-1
    H=M//L
    tags=set()
    t=0
    for j in range(256*L+256):
        if j<64 and n%2==0:
            z=power(j+2,(1<<(n//2))+1,n,modulus)
        else:
            t=(t+0x16b92e54f3b)&M
            z=t
        if z<=1:
            continue
        P=power(z,1<<u,n,modulus)^power(z,1<<v,n,modulus)
        Q=power(z,1<<a,n,modulus)^power(z,1<<b,n,modulus)
        if not P or not Q:
            continue
        tag=mul(power(P,H,n,modulus),power(Q,M-H,n,modulus),n,modulus)
        while tag not in tags:
            tags.add(tag)
            tag=mul(tag,tag,n,modulus)
        if len(tags)>=target:
            break
    return len(tags)


def run(n):
    modulus=field(n)
    count=classes=expected=exclusions=0
    for u,v,a,b,L,ex in supports(n):
        hits=exclude(n,modulus,u,v,a,b,L,L-ex)
        assert hits==L-ex,(n,u,v,a,b,L,ex,hits)
        count+=1
        classes+=L
        expected+=ex
        exclusions+=hits
    print(f'n={n} modulus={modulus} supports={count} classes={classes} expected={expected} excluded={exclusions}',flush=True)
    return count,classes,expected,exclusions


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    rows=[run(n) for n in range(11,41)]
    total=tuple(map(sum,zip(*rows)))
    print('supports, classes, expected, excluded =',total)
    assert total==(54442,4207434,198,4207236)
