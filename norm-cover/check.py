"""Check the projective cover and independently derive every bent mask.

K=L[omega], omega^2+omega+1=0. Elements of K are pairs packed in two
p-bit words. The proof is uniform, and the tests use all allowed k for p=3,5,7,9.
"""
from math import gcd
from collections import Counter


def check(p,modulus):
    q=1<<p
    def mult(x,y):
        result=0
        while y:
            if y&1: result^=x
            y>>=1
            x<<=1
            if x&q: x^=modulus
        return result

    M=[[mult(x,y) for x in range(q)] for y in range(q)]
    assert all(len(set(row))==q for row in M[1:])
    def prod(x,y):
        a,b=x%q,x//q
        c,d=y%q,y//q
        f=M[b][d]
        return (M[a][c]^f)+q*(M[b][c]^M[a][d]^f)
    def pw(x,n):
        z=1
        while n:
            if n&1:z=prod(z,x)
            x=prod(x,x)
            n>>=1
        return z

    g=next(z for z in range(q,q*q) if pw(z,(q*q-1)//3)!=1)
    C=pw(g,q+1)
    assert 0<C<q
    inv=[0]+[pw(x,q-2) for x in range(1,q)]
    assert all(M[x][inv[x]]==1 for x in range(1,q))
    for k in range(1,2*p,2):
        if gcd(k,2*p)!=1: continue
        sigma=1<<k
        rev=1<<(2*p-k)
        root=[pw(x,rev) for x in range(q)]
        assert all(pw(root[x],sigma)==x for x in range(q))
        # Mask a+q*b. The isolated projection has b=0.
        owners={a:[0] for a in range(1,q)}
        labels=set()
        for t in range(1,q):
            y=pw(inv[t],pow(sigma-1,-1,q-1))
            labels.add(y)
            for b in range(1,q):
                a=M[b][inv[t]]^root[M[M[C][t]][b]]
                owners.setdefault(a+q*b,[]).append(y)
        assert len(labels)==q-1
        cnt=Counter(len(l) for l in owners.values())
        assert cnt=={1:(q+2)*(q-1)//2,3:(q-1)*(q-2)//6}
        pairs=set()
        for line in owners.values():
            if len(line)==1:continue
            i,j,h=sorted(line)
            assert i^j==h
            for pair in ((i,j),(j,h),(i,h)):
                assert pair not in pairs
                pairs.add(pair)
        assert len(pairs)==(q-1)*(q-2)//2

        if p==3:
            # All E-linear input changes modulo multiplication by K*.
            # Test by truth tables of the component masks, without filtering supports.
            def trace(x):
                return x^pw(x,2)^pw(x,4)
            N=[pw(z,q+1) for z in range(q*q)]
            T=[prod(g,pw(z,1+sigma)) for z in range(q*q)]
            T=[h^pw(h,q) for h in T]
            assert max(N+T)<q
            tra=[sum(trace(M[a][z])<<a for a in range(q)) for z in range(q)]
            def bits(j,values):
                return sum(((tra[v]>>j)&1)<<i for i,v in enumerate(values))
            binary={}
            for a in range(q):
                for b in range(q):
                    binary[bits(a,N)^bits(b,T)]=a+q*b
            assert len(binary)==q*q
            changes=0
            three=0
            graphs=Counter()
            table4=[pw(x,4) for x in range(q*q)]
            table16=[pw(x,16) for x in range(q*q)]
            choices=[(1,c,d) for c in range(q*q) for d in range(q*q)]
            choices.extend((0,1,d) for d in range(q*q))
            choices.append((0,0,1))
            for u,v,w in choices:
                P=[prod(u,x)^prod(v,table4[x])^prod(w,table16[x]) for x in range(q*q)]
                if len(set(P))!=q*q: continue
                changes+=1
                norm=[N[x] for x in P]
                coords=[bits(j,norm) for j in (1,2,4)]
                if not all(s in binary for s in coords):continue
                masks=tuple(sorted(binary[bits(j,norm)] for j in range(1,q)))
                graphs[masks]+=1
                three+=int(u*v*w!=0)
            assert three==0 and changes==2880 and set(graphs.values())=={3}
            expected={tuple(sorted(u for u,pts in owners.items() if label in pts))
                      for label in range(q)}
            assert set(graphs)==expected
            if k==1:
                example=[m for m,pts in owners.items() if sorted(pts)==[1,2,3]]
                assert len(example)==1
                m=example[0]
                print("g",g,"C",C,"labels",*sorted(owners[m]),"mask",m%q,m//q)
            print("six bits, k",k,"input changes",changes*(q*q-1),
                  "projections",len(graphs),"three-term changes accepted",
                  three)

        # Representatives of K* modulo L*. Recover the component radical
        # from the polar equation in the proof, without using the graphs.
        seen=Counter()
        h=[prod(g,b) for b in range(q)]
        hi=[pw(v,rev) for v in h]
        scalars=[(pw(r,q-3),pw(inv[r],1+sigma)) for r in range(1,q)]
        for y in [1]+list(range(q,2*q)):
            ys,yr,iy=pw(y,sigma),pw(y,rev),pw(y,(q*q-1)-q)
            roots=[]
            for b in range(1,q):
                a=prod(iy,prod(h[b],ys)^prod(hi[b],yr))
                if a<q: roots.append((a,b))
            assert len(roots)==1
            a,b=roots[0]
            # For direction r*y the mask changes by r^-2 and r^-(1+sigma).
            for u,v in scalars:
                seen[M[a][u]+q*M[b][v]]+=1
        assert set(seen.values())=={3}
        assert set(owners).isdisjoint(seen) and len(owners)+len(seen)==q*q-1
        print("p",p,"k",k,"private",cnt[1],"triple",cnt[3],
              "bent",len(owners),"nonbent",len(seen),flush=True)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("run without -O")
    for p,m in [(3,11),(5,37),(7,131),(9,529)]:
        check(p,m)
