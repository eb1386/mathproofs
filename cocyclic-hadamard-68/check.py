"""Reconstruct every ordinary cocyclic Hadamard class of order 68."""

import argparse
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

import igraph
import numpy as np


P = 17
N = 4*P
FULL = (1 << P)-1
MOD = 103
ROOT = 8
STANDARD = ((1,1,1,1), (1,-1,1,-1), (1,-1,-1,1), (1,1,-1,-1))
THIRD = ((1,1,1,1), (1,-1,1,-1), (1,1,-1,-1), (1,-1,-1,1))
ITO_LAYOUTS = ((3,3,7,1), (7,3,3,1), (3,3,5,5), (3,5,3,5))


def require(value, message):
    if not value:
        raise ArithmeticError(message)


def symbolic_checks():
    for signs, first in ((STANDARD, {0,1}), (THIRD, {0,3})):
        moves = []
        for perm in permutations(range(4)):
            if {perm[i] for i in first} not in (first, set(range(4))-first):
                continue
            linear = [k ^ perm[0] for k in perm]
            require({linear[i] for i in first} == first, "transpose status")
            for e in product((1,-1), repeat=4):
                table = [[signs[r][c]*signs[linear[r]][perm[c]]*e[r^c]
                          for c in range(4)] for r in range(4)]
                if all(table[r][c]*table[0][0] == table[r][0]*table[0][c]
                       for r,c in product(range(4), repeat=2)):
                    require(all(linear[r]^perm[c] == perm[r^c]
                                for r,c in product(range(4), repeat=2)), "word-label identity")
                    moves.append((perm,e))
        require(len(moves)==64, "signed matching permutations")
        for h in (1,2):
            rows = [signs[r^h][h] for r in range(4)]
            cols = [signs[h][c^h]*signs[h][h] for c in range(4)]
            require(all(signs[r^h][c^h]*rows[r]*cols[c]==signs[r][c]
                        for r,c in product(range(4), repeat=2)), "block automorphism")
        row_sign = lambda h,i: signs[i^h][h]
        col_sign = lambda h,i: signs[h][i^h]*signs[h][h]
        for sign in (row_sign,col_sign):
            require(all(sign(h,i)*sign(h,i^h)==-1 for h in (1,2) for i in range(4)), "square")
            commutator = -1 if signs==STANDARD else 1
            require(all(sign(1,i)*sign(2,i^1)==commutator*sign(2,i)*sign(1,i^2)
                        for i in range(4)), "commutator")
        partitions = {s for s in product((1,3,5,7),repeat=4) if sum(t*t for t in s)==N}
        for s in partitions:
            if signs==STANDARD:
                require(any(tuple(s[j] for j in perm) in ITO_LAYOUTS for perm,e in moves), "Ito layouts")
            elif s[0]*s[3]==s[1]*s[2]:
                require(any(tuple(s[j] for j in perm)==(3,3,5,5) for perm,e in moves), "third layout")
    require(len({pow(ROOT,i,MOD) for i in range(P)})==P and pow(ROOT,P,MOD)==1,
            "primitive root in the coefficient field")


def rotate(word,h):
    return ((word<<h)|(word>>(P-h))) & FULL


@cache
def reverse(word):
    return sum(((word>>i)&1) << ((-i)%P) for i in range(P))


@cache
def words(magnitude, action):
    size=(P-magnitude)//2
    masks=sorted(sum(1<<i for i in subset) for subset in combinations(range(P),size))
    if action!="all":
        remaining=set(masks)
        reps=[]
        units=range(1,P) if action=="affine" else (1,)
        for word in masks:
            if word not in remaining:
                continue
            support=[i for i in range(P) if word>>i&1]
            orbit={sum(1<<((u*i+h)%P) for i in support) for u in units for h in range(P)}
            require(word==min(orbit) and orbit<=remaining,"word orbit")
            remaining.difference_update(orbit)
            reps.append(word)
        require(not remaining,"orbit coverage")
        masks=reps
    indices=np.arange(P,dtype=np.int32)
    indicators=(np.array(masks,dtype=np.int32)[:,None]>>indices)&1
    characters=np.array([[pow(ROOT,i*j,MOD) for j in range(1,P)] for i in range(P)],dtype=np.int32)
    spectra=(indicators @ characters)%MOD
    return masks, (spectra[:, :8], spectra[:, :7:-1])


def pair_values(a,z,symmetric):
    x,y=a
    u,v=z
    cross=(x*v+y*u if symmetric else x*v-y*u)%MOD
    norm=(x*y+u*v)%MOD
    return cross,norm


def key(cross,norm):
    # Eight base-103 digits fit in 64 bits. All sixteen digits are verified on a hit.
    value=np.zeros(len(cross),dtype=np.uint64)
    for j in range(4):
        value=(value*MOD+cross[:,j].astype(np.uint64))*MOD+norm[:,j].astype(np.uint64)
    return value


def solve(layout,symmetric):
    first,A=words(layout[0],"affine")
    second,B=words(layout[1],"all")
    third,C=words(layout[2],"cyclic")
    fourth,D=words(layout[3],"all")
    table=np.concatenate([key(*pair_values(w,B,symmetric)) for w in zip(*A)])
    order=np.argsort(table)
    table=table[order]
    matches=[]
    for j,w in enumerate(zip(*C)):
        cross,norm=pair_values(w,D,symmetric)
        target_norm=(P-norm)%MOD
        for parity in ((1,) if symmetric else (1,-1)):
            target_cross=cross if symmetric else (-parity*cross)%MOD
            short=key(target_cross,target_norm)
            lo=np.searchsorted(table,short)
            hi=np.searchsorted(table,short,side="right")
            for d in np.flatnonzero(lo<hi):
                for code in order[lo[d]:hi[d]]:
                    a,b=divmod(int(code),len(second))
                    c0,n0=pair_values((A[0][a],A[1][a]),(B[0][b:b+1],B[1][b:b+1]),symmetric)
                    if np.array_equal(c0[0],target_cross[d]) and np.array_equal(n0[0],target_norm[d]):
                        if symmetric:  # Pair order W,Z,X,Y.
                            matches.append((first[a],third[j],fourth[d],second[b]))
                        else:          # Pair order W,X,Y,Z.
                            matches.append((first[a] if parity==1 else first[a]^FULL,
                                            second[b],third[j],fourth[d]))
    require(len(set(matches))==len(matches),"repeated tuple")
    return matches


def matrix(v,kind):
    signs=THIRD if kind=="third" else STANDARD
    flipped={"third":(1,2),"ito":(2,3),"williamson":()}[kind]
    blocks=[[((reverse(v[r^c]) if r in flipped else v[r^c]) ^
              (FULL if signs[r][c]<0 else 0)) for c in range(4)] for r in range(4)]
    rows=[sum(rotate(block,h)<<(P*c) for c,block in enumerate(row))
          for row in blocks for h in range(P)]
    require(all((a^b).bit_count()==N//2 for a,b in combinations(rows,2)),"literal Gram matrix")
    return rows


def transpose(rows):
    return [sum(((r>>j)&1)<<i for i,r in enumerate(rows)) for j in range(N)]


def graph_signature(rows):
    # Opposite signed vertices on the same side have disjoint neighborhoods.
    # Other pairs share 34 neighbors, so the graph recovers the signed pairs.
    edges=[(2*i+s,2*N+2*j+(s^((row>>j)&1))) for i,row in enumerate(rows)
           for j in range(N) for s in (0,1)]
    colors=[0]*(2*N)+[1]*(2*N)
    graph=igraph.Graph(n=4*N,edges=edges)
    perm=graph.canonical_permutation(color=colors)
    stride=(4*N+7)//8
    form=bytearray(4*N*(stride+1))
    for i in range(2*N,4*N):
        form[perm[i]]=1
    for i,j in edges:
        a,b=sorted((perm[i],perm[j]))
        form[4*N+stride*a+b//8] |= 1<<(b%8)
    return bytes(form),graph,colors


@cache
def amicable(a,b):
    return all((a & rotate(b,h)).bit_count()==(b & rotate(a,h)).bit_count() for h in range(1,9))


def williamson(ito):
    # Undo the only Ito normalization that need not preserve a Williamson-type
    # matrix: rotate Y,Z together relative to W,X. All six pairs must be amicable.
    for a,b,c,d in ito:
        if not amicable(a,b) or not amicable(c,d):
            continue
        for h in range(P):
            u,v=rotate(c,h),rotate(d,h)
            if all(amicable(x,y) for x,y in product((a,b),(u,v))):
                yield (a,b,u,v)


def main(out):
    symbolic_checks()
    third=solve((3,5,3,5),True)
    ito=[v for layout in ITO_LAYOUTS for v in solve(layout,False)]
    require(len(set(third))==len(third)==1500 and len(set(ito))==len(ito)==2688,
            "complete normal-form counts")
    print("1,500 normalized third-array tuples and 2,688 normalized Ito tuples",flush=True)

    third_classes={}
    for v in third:
        form,g,colors=graph_signature(matrix(v,"third"))
        if form not in third_classes:
            require(g.count_automorphisms(color=colors)==136,"signed automorphism group")
            third_classes[form]=v
    require(len(third_classes)==732,"third-array classes")
    print("732 third-array classes, each with signed automorphism group of order 136",flush=True)

    ito_classes={}
    for v in ito:
        form,_,_=graph_signature(transpose(matrix(v,"ito")))
        ito_classes.setdefault(form,v)
    require(len(ito_classes)==1426 and third_classes.keys().isdisjoint(ito_classes),"Ito classes")
    print("1,426 transposed-Ito classes, disjoint from all 732 third-array classes",flush=True)

    wtm={graph_signature(matrix(v,"williamson"))[0] for v in set(williamson(ito))}
    require(len(wtm)==5 and wtm<=ito_classes.keys(),"Williamson-type coverage")
    print("all five circulant Williamson-type classes occur among the transposed-Ito classes",flush=True)
    if out:
        with out.open("w",encoding="ascii") as stream:
            for label,classes in (("third",third_classes),("transposed-Ito",ito_classes)):
                for v in sorted(classes.values()):
                    print(label,*v,file=stream)
    print("2,158 cocyclic Hadamard equivalence classes of order 68")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--representatives",type=Path,metavar="FILE",
                        help="write one four-word representative of every class")
    main(parser.parse_args().representatives)
