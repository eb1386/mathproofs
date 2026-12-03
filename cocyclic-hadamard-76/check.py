"""Audit all transposed Ito and Williamson-type signed matrices at order 76.

Each upper-bound identification is equality of complete matrices after explicit
signed row and column permutations. Independent quartet histograms from the
C++ checker give the corresponding Ito lower bound whenever the counts agree.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, permutations, product
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import igraph


P = 19
N = 4*P
MASK = (1 << P) - 1
SIGNS = ((1,1,1,1),(1,-1,1,-1),(1,-1,-1,1),(1,1,-1,-1))


def verify(test, issue):
    if not test:
        raise ArithmeticError(issue)


def check_actions():
    layouts = ((1,1,5,7),(1,5,1,7),(1,5,5,5),(3,3,3,7))
    moves = []
    for perm in permutations(range(4)):
        if {perm[0],perm[1]} not in ({0,1},{2,3}):
            continue
        linear = [k^perm[0] for k in perm]
        verify(all(linear[r]^perm[c]==perm[r^c] for r,c in product(range(4),repeat=2)),
               "action on words")
        verify(all(r//2==linear[r]//2 for r in range(4)), "action preserves transpose status")
        for e in product((-1,1),repeat=4):
            table=[[SIGNS[r][c]*SIGNS[linear[r]][perm[c]]*e[r^c] for c in range(4)] for r in range(4)]
            if all(table[r][c]*table[0][0]==table[r][0]*table[0][c]
                   for r,c in product(range(4),repeat=2)):
                moves.append((perm,e))
    verify(len(moves)==64 and len({v for v,e in moves})==8, "matching-preserving signed moves")
    verify({e for v,e in moves if v==(0,1,2,3)}==
           {e for e in product((-1,1),repeat=4) if e.count(-1)%2==0}, "word sums")
    for v in product(range(1,9,2),repeat=4):
        if sum(s*s for s in v)==N:
            verify(any(tuple(v[i] for i in perm) in layouts for perm,e in moves),"layout coverage")

    # Compute the same group on both signed index sets. The signs and internal
    # position encode the whole template entry, before any particular words.
    for kind in ("ito","williamson"):
        generators=[]
        for h in (0,1,2):
            epsilon=-1 if kind=="ito" and h==2 else 1
            row_sign=[SIGNS[i^h][h] for i in range(4)]
            col_sign=[SIGNS[h][i^h]*SIGNS[h][h] for i in range(4)]
            verify(all(SIGNS[r^h][c^h]*row_sign[r]*col_sign[c]==SIGNS[r][c]
                       for r,c in product(range(4),repeat=2)), "signed template action")
            if kind=="ito":
                verify(all(epsilon*(1 if (r^h)<2 else -1)==(1 if r<2 else -1)
                           for r in range(4)), "word offsets")
            gen=[]
            for side in range(2):
                for r in range(4):
                    for i in range(P):
                        for s in range(2):
                            dest=(r^h)*P+(epsilon*i+int(h==0))%P
                            neg=(row_sign if side==0 else col_sign)[r]<0
                            gen.append(2*N*side+2*dest+(s^neg))
            verify(len(set(gen))==4*N,"signed permutation")
            generators.append(gen)
        identity=tuple(range(4*N))
        group={identity}
        queue=[identity]
        while queue:
            elt=queue.pop()
            for gen in generators:
                new=tuple(gen[k] for k in elt)
                if new not in group:
                    group.add(new)
                    queue.append(new)
        verify(len(group)==2*N and tuple(i^1 for i in identity) in group, "central sign")
        verify(len({g[0] for g in group})==2*N and len({g[2*N] for g in group})==2*N,
               "regular actions on signed rows and signed columns")


def rotate(a, k):
    return ((a << k) | (a >> (P-k))) & MASK


def reverse(a):
    return sum(((a >> j)&1) << ((-j)%P) for j in range(P))


def amicable(a, b):
    return all((a & rotate(b,k)).bit_count() == (b & rotate(a,k)).bit_count()
               for k in range(1,(P+1)//2))


def aligned_williamson(ito_inputs):
    # Independent motions of the two Ito pairs reduce to one relative shift
    # when recovering all Williamson quadruples; the common shift is harmless.
    for a,b,c,d in ito_inputs:
        if amicable(a,b) and amicable(c,d):
            for shift in range(P):
                u,v = rotate(c,shift),rotate(d,shift)
                if all(amicable(x,y) for x,y in product((a,b),(u,v))):
                    yield a,b,u,v


def matrix(v, kind):
    blocks = [[(reverse(v[r^c]) if kind in ("ito","transposed-Ito") and r>=2 else v[r^c]) ^
               (MASK if SIGNS[r][c]<0 else 0) for c in range(4)] for r in range(4)]
    rows = [sum(rotate(w,i) << (c*P) for c,w in enumerate(block)) for block in blocks for i in range(P)]
    if kind=="transposed-Ito":
        rows = [sum(((w>>j)&1) << i for i,w in enumerate(rows)) for j in range(N)]
    verify(all((a^b).bit_count()==N//2 for a,b in combinations(rows,2)), "Gram equation")
    return rows


def oriented_pairs(canon, offset):
    # Choose a representative of each antipodal signed pair and sort by its
    # canonical vertex label. Exactly one orientation of each projective line
    # appears. Relative sign and the permutation are both explicit.
    order = []
    for i in range(N):
        a,b = canon[offset+2*i:offset+2*i+2]
        order.append((min(a,b),i,int(b<a)))
    return [(i,s) for label,i,s in sorted(order)]


def normal_form(task):
    kind, words = task
    rows = matrix(words, kind)
    edges = [(2*i+s, 2*N+2*j+(s^((a>>j)&1))) for i,a in enumerate(rows)
             for j in range(N) for s in (0,1)]
    graph = igraph.Graph(n=4*N,edges=edges)
    canon = graph.canonical_permutation(color=[0]*(2*N)+[1]*(2*N))
    pr,pc = oriented_pairs(canon,0),oriented_pairs(canon,2*N)
    form = tuple(sum((u^v^((rows[i]>>j)&1)) << pos for pos,(j,v) in enumerate(pc))
                 for i,u in pr)
    return form


def load_tuples(path):
    return [tuple(map(int,line.split())) for line in path.read_text(encoding="ascii").splitlines()]


def main(args):
    check_actions()
    inputs = load_tuples(args.integer)
    verify(len(inputs)==len(set(inputs))==5468,"normalized input coverage")
    if args.fourier:
        other=load_tuples(args.fourier)
        verify(len(other)==len(inputs) and set(other)==set(inputs),"enumerations disagree")
    labels = list(map(int,args.histograms.read_text(encoding="ascii").splitlines()))
    verify(len(inputs)==len(labels),"missing quartet labels")
    extra = sorted(set(aligned_williamson(inputs)))
    print(len(inputs),"Ito tuples and",len(extra),"aligned Williamson tuples",flush=True)
    ito,wtm,hist = {},{},{}
    jobs = [("transposed-Ito",w) for w in inputs] + [("Williamson",w) for w in extra]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for k,(job,answer) in enumerate(zip(jobs,pool.map(normal_form,jobs,chunksize=4))):
            kind,words = job
            if kind=="transposed-Ito":
                if answer in hist:
                    verify(hist[answer]==labels[k],"equivalent matrices have unequal quartet statistics")
                else:
                    hist[answer]=labels[k]
                ito.setdefault(answer,[]).append(words)
            else:
                wtm.setdefault(answer,[]).append(words)
            if getattr(args,"progress",True) and (k+1)%1000==0:
                print("processed",k+1,flush=True)
    print("ordinary Ito classes",len(ito),"quartet lower bound",len(set(labels)),flush=True)
    print("Ito tuple multiplicities",sorted(Counter(map(len,ito.values())).items()))
    print("Williamson-type classes",len(wtm),"also transposed-Ito",len(wtm.keys() & ito.keys()))
    print("signed cocyclic classes",len(wtm.keys() | ito.keys()),flush=True)
    verify(len(wtm)==11,"published Williamson-type comparison")
    verify(len(ito)==len(set(labels)),"quartet lower bound leaves unresolved pairs")
    if args.duals:
        dual = dict(tuple(map(int,line.split())) for line in args.duals.read_text().splitlines())
        verify(set(dual)==set(labels) and all(dual.get(y)==x for x,y in dual.items()),
               "transposition must act on all quartet signatures")
        verify(wtm.keys()<=ito.keys(),"Williamson union for transpose count")
        fixed = [form for form,label in hist.items() if dual[label]==label]
        for form in fixed:
            verify(normal_form(("ito",ito[form][0]))==form,"self-transpose signed witness")
        print(len(fixed),"self-transpose ordinary classes;")
        print((len(ito)+len(fixed))//2,"classes allowing transposition")
    if args.representatives:
        with args.representatives.open("w",encoding="ascii") as f:
            for label,words in sorted([("transposed-Ito",v[0]) for v in ito.values()]
                   + [("Williamson",wtm[f][0]) for f in wtm.keys()-ito.keys()]):
                print(label,*words,file=f)


INTEGER = r'''
// Integer-only count of the figure-1 Ito arrays. Pass --list for all tuples.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <limits>
#include <vector>

using U = unsigned;
constexpr int p = 19;
constexpr int frequencies = (p-1)/2;
constexpr U full = (1u << p) - 1;
using Four = std::array<int,4>;

U rotate(U w, int k) { return ((w << k) | (w >> (p-k))) & full; }
U decimate(U w,int u) {
    U v=0;
    for(int i=0;i<p;++i) v |= ((w >> i)&1u) << ((i*u)%p);
    return v;
}
struct Word {
    U mask;
    std::array<U,frequencies> shifts;
    std::array<int,frequencies> norm;
};
std::vector<Word> words(int sum, int norm) {
    std::vector<Word> out;
    for(U w=0;w<=full;++w) {
        if(p-2*std::popcount(w)!=sum) continue;
        bool minimal=true;
        for(int u=1; minimal && u<(norm==2 ? p : 2); ++u) {
            U v=decimate(w,u);
            for(int h=0;h<(norm==0 ? 1 : p);++h) {
                if(rotate(v,h)<w) {minimal=false;break;}
            }
        }
        if(minimal) {
            Word value{w};
            for(int j=0;j<frequencies;++j) {
                value.shifts[j]=rotate(w,j+1);
                value.norm[j]=std::popcount(w & value.shifts[j]);
            }
            out.push_back(value);
        }
    }
    return out;
}
int difference(const Word& a,const Word& b,int j) {
    return std::popcount(a.mask & b.shifts[j])-std::popcount(b.mask & a.shifts[j]);
}
int norm(const Word& a,const Word& b,int j) {return a.norm[j]+b.norm[j];}

std::uint64_t key(const Word& a,const Word& b, bool query,int pi,int total) {
    std::uint64_t out=0;
    for(int j=0;j<6;++j) {
        int delta = difference(a,b,j);
        int energy = norm(a,b,j);
        if(query) {delta *= -pi; energy = total-energy;}
        if(energy<0 || energy>31) return UINT64_MAX;
        out = (out<<10) | ((delta+16)<<5) | energy;
    }
    return out;
}
// Bucket chains store indices into a flat list of candidate pairs.
// Full 60-bit keys select a bucket match; all nine shifts are rechecked.
struct Index {
    static constexpr unsigned end = std::numeric_limits<unsigned>::max();
    std::vector<std::uint64_t> codes;
    std::vector<unsigned> heads, next;
    explicit Index(std::size_t n) : codes(n),heads(std::bit_ceil((n+1)/2),end),next(n) {}
    unsigned bucket(std::uint64_t value) const {
        value^=value>>30; value*=0xbf58476d1ce4e5b9ULL;
        value^=value>>27; value*=0x94d049bb133111ebULL; value^=value>>31;
        return unsigned(value & (heads.size()-1));
    }
    void add(unsigned i,std::uint64_t value) {
        unsigned h=bucket(value);
        codes[i]=value;next[i]=heads[h];heads[h]=i;
    }
};
int main(int argc,char** argv) {
    bool list = argc==2 && std::string_view(argv[1])=="--list";
    int all=0;
    for(Four sums:std::array<Four,4>{{{1,1,5,7},{1,5,1,7},{1,5,5,5},{3,3,3,7}}}) {
        const auto w=words(sums[0],2), x=words(sums[1],0), y=words(sums[2],1), z=words(sums[3],0);
        const int total=p-(sums[0]+sums[1]+sums[2]+sums[3])/2;
        std::cerr<<"build "<<w.size()*x.size()<<" query "<<y.size()*z.size()<<std::endl;
        Index table(w.size()*x.size());
        for(int i=0;i<int(w.size());i++) for(int j=0;j<int(x.size());j++)
            table.add(unsigned(i*x.size()+j),key(w[i],x[j],false,1,total));
        for(int pi:{1,-1}) {
            int hits=0;
            for(const Word& c:y) for(const Word& d:z) {
                auto ks=key(c,d,true,pi,total);
                if(ks==UINT64_MAX) continue;
                for(unsigned idx=table.heads[table.bucket(ks)];idx!=Index::end;idx=table.next[idx]) {
                    if(table.codes[idx]!=ks)continue;
                    auto i=idx/x.size(),j=idx%x.size();
                    bool match=true;
                    for(int t=0;t<frequencies && match;++t)
                        match = norm(w[i],x[j],t)+norm(c,d,t)==total &&
                                difference(w[i],x[j],t)==-pi*difference(c,d,t);
                    if(match) {
                        ++hits;
                        if(list)std::cout<<(pi==1?w[i].mask:(full^w[i].mask))<<" "<<x[j].mask<<" "<<c.mask<<" "<<d.mask<<"\n";
                    }
                }
            }
            std::cout.flush();
            all+=hits;
            std::cerr<<sums[0]<<","<<sums[1]<<","<<sums[2]<<","<<sums[3]<<" parity "<<pi<<" count "<<hits<<"\n";
        }
    }
    std::cerr<<"total "<<all<<"\n";

}
'''

QUARTETS = r'''
#define BLOCK_LENGTH 19
// Exact invariants for ordinary signed equivalence. Input: four Ito words per line.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string_view>
#include <vector>

#ifndef BLOCK_LENGTH
#define BLOCK_LENGTH 17
#endif
constexpr int p=BLOCK_LENGTH, n=4*p;
static_assert(n<128 && (p==17 || p==19));
struct Bits { std::uint64_t lo=0, hi=0; };
Bits operator^(Bits a,Bits b) { return {a.lo^b.lo,a.hi^b.hi}; }
void set(Bits& v,int i) {
    if(i<64) v.lo|=std::uint64_t(1)<<i;
    else v.hi|=std::uint64_t(1)<<(i-64);
}
int weight(Bits a) { return std::popcount(a.lo)+std::popcount(a.hi); }
using Mat=std::array<Bits,n>;
using Hist=std::array<std::uint16_t,n/4+1>;

// Every simultaneous translation of internal indices permutes the rows and
// columns of each matrix. It suffices to fix the first index within its block.
std::vector<Hist> signatures(const Mat& m) {
    std::vector<Hist> out;
    for(int a=0;a<n;a+=p) for(int b=0;b<n;++b) if(a!=b) {
        Bits pair=m[a]^m[b];Hist h{};
        for(int c=0;c<n;++c) if(c!=a && c!=b) {
            Bits triple=pair^m[c];
            for(int d=0;d<c;++d) if(d!=a && d!=b) {
                const int score=std::abs(n-2*weight(triple^m[d]));
                if(score%4)throw std::runtime_error("invalid quartet parity");
                ++h[score/4];
            }
        }
        out.push_back(h);
    }
    std::sort(out.begin(),out.end());
    return out;
}
int main(int argc,char** argv) {
    const bool duals = argc==2 && std::string_view(argv[1])=="--duals";
    if(argc>1 && !duals) throw std::runtime_error("expected --duals or no arguments");
    std::array<unsigned,4> words;
    constexpr int sign[4][4]={{1,1,1,1},{1,-1,1,-1},{1,-1,-1,1},{1,1,-1,-1}};
    std::map<std::vector<Hist>,unsigned> classes;
    int lines=0;
    while(std::cin>>words[0]>>words[1]>>words[2]>>words[3]) {
        Mat rows{},cols{};
        for(int r=0;r<4;r++)for(int c=0;c<4;c++)for(int i=0;i<p;i++)for(int j=0;j<p;j++){
            int k=(p+(r<2?j-i:i-j))%p;
            if( ((words[r^c]>>k&1u)!=0) != (sign[r][c]<0) ) {
                set(rows[r*p+i],c*p+j);set(cols[c*p+j],r*p+i);
            }
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            if(weight(rows[i]^rows[j])!=n/2)throw std::runtime_error("row orthogonality");
        }
        auto flag=signatures(cols);
        const auto dual=signatures(rows);flag.insert(flag.end(),dual.begin(),dual.end());
        auto [it,fresh]=classes.try_emplace(std::move(flag),unsigned(classes.size()));
        if(!duals)std::cout<<it->second<<"\n";
        ++lines;
    }
    if(duals) {
        for(const auto& [signature,id]:classes) {
            auto swapped=signature;
            std::rotate(swapped.begin(),swapped.begin()+swapped.size()/2,swapped.end());
            auto found=classes.find(swapped);
            std::cout<<id<<" "<<(found==classes.end()?-1:int(found->second))<<"\n";
        }
    }
    std::cerr<<lines<<" inputs, "<<classes.size()<<" distinct pairs of full quartet histograms\n";
}
'''

def build(directory, source, stem):
    code = directory / (stem+".cpp")
    code.write_text(source,encoding="ascii")
    exe = directory / (stem + (".exe" if os.name=="nt" else ""))
    if os.name=="nt":
        cl = shutil.which("cl")
        command = ["cl","/nologo","/O2","/EHsc","/std:c++20",code.name,"/Fe"+exe.name]
        if cl:
            subprocess.run(command,cwd=directory,check=True,stdout=subprocess.PIPE)
            return exe
        where = Path(os.environ.get("ProgramFiles(x86)",r"C:\Program Files (x86)"),
                     "Microsoft Visual Studio","Installer","vswhere.exe")
        if where.is_file():
            install = subprocess.check_output([str(where),"-latest","-products","*","-requires",
                "Microsoft.VisualStudio.Component.VC.Tools.x86.x64","-property","installationPath"],
                encoding="utf-8").strip()
            vc = Path(install,"VC","Auxiliary","Build","vcvars64.bat")
            if vc.is_file():
                driver=directory/"build.cmd"
                driver.write_text('@call "'+str(vc)+'" >nul\n@if errorlevel 1 exit /b 1\n@'
                                  +' '.join(command)+'\n@exit /b %errorlevel%\n',encoding="utf-8")
                subprocess.run(["cmd.exe","/d","/c",driver.name],cwd=directory,
                               check=True,stdout=subprocess.PIPE)
                return exe
    cxx = os.environ.get("CXX") or shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
    if not cxx:
        raise RuntimeError("A C++20 compiler is required.")
    subprocess.run([cxx,"-std=c++20","-O3","-march=native",str(code),"-o",str(exe)],check=True)
    return exe


def collect(command, outfile, infile=None):
    with outfile.open("wb") as dst:
        if infile is None:
            run=subprocess.run(command,stdout=dst,stderr=subprocess.PIPE,check=True)
        else:
            with infile.open("rb") as src:
                run=subprocess.run(command,stdin=src,stdout=dst,stderr=subprocess.PIPE,check=True)
    return run.stderr.decode("ascii").splitlines()


def replay():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--workers",type=int,default=2)
    cli.add_argument("--representatives",type=Path)
    cli.add_argument("--compare-fourier",dest="fourier",type=Path)
    args=cli.parse_args()
    args.progress=False
    with tempfile.TemporaryDirectory(prefix="cocyclic76-") as tmp:
        directory=Path(tmp)
        gen=build(directory,INTEGER,"integer")
        count=build(directory,QUARTETS,"quartets")
        args.integer=directory/"quadruples.txt"
        args.histograms=directory/"groups.txt"
        args.duals=directory/"duals.txt"
        report=collect([str(gen),"--list"],args.integer)
        verify(report[-1]=="total 5468","integer-only exhaustive search")
        report=collect([str(count)],args.histograms,args.integer)
        dual_report=collect([str(count),"--duals"],args.duals,args.integer)
        verify(report==dual_report==["5468 inputs, 3335 distinct pairs of full quartet histograms"],
               "independent quartet count")
        main(args)


if __name__=="__main__":
    replay()
