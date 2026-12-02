"""Verify Russo's eleven order-356 matrices and their 22 four-row signatures.

Run python check.py. NumPy and Numba accelerate the exact CPU count when
available. The standard-library fallback can also be selected with --python.
Inputs: https://hadamards.com/cells/n89-skew-sds.txt and
https://hadamards.com/matrices/skew-356.txt, retrieved 2026-12-02.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations
from math import comb
import os


N, M = 356, 89
SDS_SHA = "46d190d61c22393b04e0bc55b81efd2058885ec69b1c096e42487183f38e6530"
FIRST_SHA = "f1ab09ae343311c1b3f0dd139b3a98e3e9666f799e4ded7ec256f9160b37fc25"

# Digit j of each integer is 1 exactly when Russo's j-th sign is negative.
MASKS = (
    0x154998d61e1e5399b55fe, 0xa022c2c04d38ea4d1ac47e, 0x74caaf4a923f96d811390e,
    0x1203f3fc61d245331458892, 0x1816b7b2518c102a868f86e, 0x116ef1806d0551a4c4cd086,
    0x4522d309ebb13467bf2878, 0x5cfd2facc22ef3282d0316, 0x15b59308c9faf5739ae3fe,
    0x1722a585499f8060923a986, 0x11f15c861b7a4af4f8c994, 0x5ce96f709a2e9bc425a316,
    0xa26d0a17ccef8e53535fe, 0x2e5865cdcb79008c15d40e, 0x6e246c0d0bbce297450244,
    0x1d93ef188da9f16b20ba9fe, 0x15aa7a418e7b0060606892e, 0x864c7ae8527923d4dd737a,
    0x1b7843a2b99b85a3d9637fe, 0x33715ee9db48a0facc0b5e, 0xf235dd2a76fdd7d9611f1a,
    0x10dc1270e920130c33b52ae, 0xc75cd86d4302c08957e24a, 0x7699271f945fdab810a7b2,
    0x1cb40cd1d65f2ed6af317fe, 0xc9ee0b9dd25069d5f1ed7e, 0xc7c724ee994809ed5365fc,
    0x1b402d31cdb85c5cbbf2bfe, 0x13eb544f664c287b14c69f6, 0x63d4d34260d3d5103d0262,
    0x171922265ab7da7e3fa18fe, 0x12c065cc50fb4b984c553ee, 0x7f7a75a77765893c5a2bec,
    0x22d14040c3ba60ad2399be, 0x38b00e26beb959902d95a, 0x25aac92c73f458b3b78772,
)
# Indices of the four blocks, in the author's published order.
INDICES = (
    (0, 1, 2, 3),
    (0, 4, 5, 6),
    (7, 8, 9, 10),
    (11, 12, 13, 14),
    (0, 15, 16, 17),
    (0, 18, 19, 20),
    (0, 21, 22, 23),
    (0, 24, 25, 26),
    (0, 27, 28, 29),
    (0, 30, 31, 32),
    (0, 33, 34, 35),
)
EXPECTED = ((186,188),(187,192),(280,284),(154,153),(220,217),(230,226),
            (210,207),(237,228),(121,130),(167,156),(196,200))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def text_rows(rows, width):
    return b"".join(bytes(45 if r>>j & 1 else 43 for j in range(width))+b"\n" for r in rows)


def build(indices):
    blocks=[MASKS[idx] for idx in indices]
    labels=((1,2,3,4),(-2,1,-4,3),(-3,4,1,-2),(-4,-3,2,1))
    rows=[]
    for i in range(N):
        u,x=divmod(i,M)
        bits=0
        for j in range(N):
            v,y=divmod(j,M)
            label=labels[u][v]
            if u==v:
                t=(y-x)%M
            elif u==0 or v==0:
                t=(-1-y-x)%M
            else:
                t=(1+x+y)%M
            negative=(blocks[abs(label)-1]>>t & 1) ^ (label<0)
            bits |= negative<<j
        rows.append(bits)
    return rows


def transpose(rows):
    return [sum((row>>j & 1)<<i for i,row in enumerate(rows)) for j in range(N)]


def tournament_control(rows,p):
    # Conjugate by the signs in row p, remove p, and orient positive entries.
    negative=rows[p]
    all_bits=(1<<N)-1
    vertices=all_bits^(1<<p)
    out=[]
    for i,row in enumerate(rows):
        if i==p:
            continue
        switched=row^negative^(all_bits if negative>>i & 1 else 0)
        out.append((~switched)&vertices&~(1<<i))
    require(all(r.bit_count()==177 for r in out),"Tournament outdegree differs")
    require(all((a&b).bit_count()==88 for a,b in combinations(out,2)),
            "Tournament common-opponent count differs")


def python_count(args):
    rows,width,threshold=args
    n=len(rows)
    small=(width-threshold)//2
    large=width-small
    total=0
    roots=[[0,0] for _ in rows]
    for i in range(n-3):
        for j in range(i+1,n-2):
            pair=rows[i]^rows[j]
            for k in range(j+1,n-1):
                triple=pair^rows[k]
                for l in range(k+1,n):
                    minus=(triple^rows[l]).bit_count()
                    total+=(minus<=small or minus>=large)
                    score=abs(width-2*minus)
                    if score==36 or score==60:
                        slot=int(score==60)
                        roots[i][slot]+=1
                        roots[j][slot]+=1
                        roots[k][slot]+=1
                        roots[l][slot]+=1
    return total,roots


def compile_counter(np,nb):
    from numba.extending import intrinsic

    @intrinsic
    def popcount(typing_context, value):
        def emit(context, builder, signature, args):
            return builder.ctpop(args[0])
        return value(value),emit

    @nb.njit(parallel=True)
    def fast(words,width,threshold):
        n=words.shape[0]
        small=(width-threshold)//2
        large=width-small
        # Interleave the first-row indices to balance long and short suffixes.
        pieces=nb.get_num_threads()*4
        counts=np.zeros(pieces,dtype=np.int64)
        rooted=np.zeros((pieces,n,2),dtype=np.int32)
        for part in nb.prange(pieces):
            hits=0
            for i in range(part,n-3,pieces):
                for j in range(i+1,n-2):
                    a0=words[i,0]^words[j,0]
                    a1=words[i,1]^words[j,1]
                    a2=words[i,2]^words[j,2]
                    a3=words[i,3]^words[j,3]
                    a4=words[i,4]^words[j,4]
                    a5=words[i,5]^words[j,5]
                    for k in range(j+1,n-1):
                        b0=a0^words[k,0]
                        b1=a1^words[k,1]
                        b2=a2^words[k,2]
                        b3=a3^words[k,3]
                        b4=a4^words[k,4]
                        b5=a5^words[k,5]
                        for l in range(k+1,n):
                            d=(popcount(b0^words[l,0])+popcount(b1^words[l,1])
                               +popcount(b2^words[l,2])+popcount(b3^words[l,3])
                               +popcount(b4^words[l,4])+popcount(b5^words[l,5]))
                            if d<=small or d>=large:
                                hits+=1
                            magnitude=abs(width-2*np.int64(d))
                            if magnitude==36 or magnitude==60:
                                slot=1 if magnitude==60 else 0
                                rooted[part,i,slot]+=1
                                rooted[part,j,slot]+=1
                                rooted[part,k,slot]+=1
                                rooted[part,l,slot]+=1
            counts[part]=hits
        return np.sum(counts), rooted

    def count(args):
        rows,width,threshold=args
        packed=b"".join(row.to_bytes(48,"little") for row in rows)
        words=np.frombuffer(packed,dtype="<u8").reshape((-1,6)).astype(np.uint64,copy=False)
        total,roots=fast(words,width,threshold)
        return int(total),np.sum(roots,axis=0,dtype=np.int64).tolist()
    return count


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python",action="store_true",help="use only the Python standard library")
    args=parser.parse_args()
    require(all(0<=w<1<<M for w in MASKS),"Invalid packed input")
    board=b"".join(b" ".join(text_rows([MASKS[t]],M).rstrip(b"\n") for t in indices)+b"\n"
                   for indices in INDICES)
    require(sha256(board).hexdigest()==SDS_SHA,"Published sequence file digest differs")
    all_jobs=[]
    for idx,indices in enumerate(INDICES):
        h=build(indices)
        if idx==0:
            require(sha256(text_rows(h,N)).hexdigest()==FIRST_SHA,"Published matrix digest differs")
        ht=transpose(h)
        for j,(r,c) in enumerate(zip(h,ht)):
            require((r^c)==((1<<N)-1)^(1<<j) and not r>>j&1,"Skew identity failed")
        require(all((r^s).bit_count()==N//2 for r,s in combinations(h,2)),
                "Hadamard orthogonality failed")
        tournament_control(h,idx)
        tournament_control(ht,idx)
        all_jobs.extend([(h,N,108),(ht,N,108)])
    native=None
    if not args.python:
        try:
            import numpy as np
            import numba as nb
        except ImportError:
            pass
        else:
            nb.set_num_threads(min(8,nb.get_num_threads()))
            native=compile_counter(np,nb)
    if native is not None:
        for rows,_,_ in all_jobs:
            sample=rows[::13]
            args_small=(sample,N,20)
            require(native(args_small)==python_count(args_small),"Independent subset mismatch")
        outcomes=[native(task) for task in all_jobs]
    else:
        with ProcessPoolExecutor(max_workers=min(8,os.cpu_count() or 1)) as pool:
            outcomes=list(pool.map(python_count,all_jobs))
    counts=[v for v,_ in outcomes]
    for _,roots in outcomes:
        require(len({tuple(r) for r in roots})==N,"Rooted signature collision")
    signature_bytes="".join(f"{a} {b}\n" for _,rows in outcomes for a,b in rows).encode("ascii")
    require(sha256(signature_bytes).hexdigest()=="34b567d95b63af144398557cdc8f94253a84810e36286e95816a3c4270882841","Rooted reference mismatch")
    pairs=list(zip(counts[::2],counts[1::2]))
    require(tuple(pairs)==EXPECTED and len(set(counts))==22,"Signatures differ")
    print("eleven published quadruples and the first published matrix match the source files")
    print(f"each profile tests all {comb(N,4):,} unordered sets of four rows")
    for i,(r,c) in enumerate(pairs,1):
        print(f"matrix {i}: {r} row sets and {c} column sets reach 232 matching product signs")
    print("all 22 counts differ, including after transposition")
    print("each of the 22 orientations has 356 different rooted signature pairs at 36 and 60")
    require(len(counts)*N==7832,"Wrong orbit count")
    print("7832 tournaments on 355 players; each player beats 177 and every pair beats 88 common opponents")


if __name__=="__main__":
    main()
