"""Release driver for the ordinary Paley-44 threshold calculation.

The standalone checker includes the literal source of each computational stage.
Run with Python 3.10+, NumPy 2+, and a C++20 compiler.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from fractions import Fraction
from math import comb
from pathlib import Path


SEEDS = ("20805040009", "42200024410", "20043008c00", "44602002200", "200c18006")
ORBIT_COUNTS = (2597585, 294557, 4273, 754, 37)
INCIDENCES = (2713680431, 306995379, 4459917, 786287, 38546)
GAPS = {8:(3461,4045,4338,3875),9:(66,66,75,61),13:(119,111,129,113)}
STAGES = ("canonical_ranks", "quarter_cpu", "seven_cover", "quarter_transport30",
          "quarter_shadow", "quarter_transport", "quarter_gap_orbits",
          "quarter_method_referee", "upper_fiber")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def run(args, cwd, env, accepted=(0,)):
    result = subprocess.run([str(a) for a in args], cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode not in accepted:
        raise RuntimeError(f"{args[0]} exited {result.returncode}\n{result.stdout}\n{result.stderr}")
    return result.stdout, result.returncode


def compiler_environment():
    env = os.environ.copy()
    if os.name == "nt":
        if not shutil.which("cl"):
            vswhere = Path(os.environ.get("ProgramFiles(x86)", ""))/"Microsoft Visual Studio/Installer/vswhere.exe"
            if vswhere.exists():
                root = subprocess.check_output([vswhere,"-latest","-products","*","-requires",
                    "Microsoft.VisualStudio.Component.VC.Tools.x86.x64","-property","installationPath"],
                    text=True).strip()
                setup = Path(root)/"VC/Auxiliary/Build/vcvars64.bat"
                if root and setup.is_file():
                    cmd = f'call "{setup}" >nul && set'
                    output = subprocess.check_output(f'"{env["COMSPEC"]}" /u /d /c {cmd}')
                    for line in output.decode("utf-16le").splitlines():
                        if "=" in line and not line.startswith("="):
                            name,value=line.split("=",1)
                            env[name.upper()]=value
        cl=shutil.which("cl",path=env.get("PATH"))
        if cl:
            return cl, env
    compiler = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++")
    need(compiler, "install a C++20 compiler or run inside a Visual Studio developer prompt")
    return compiler, env


def compile_stages(scratch, threads):
    compiler,env=compiler_environment()
    env["OMP_NUM_THREADS"]=str(threads)
    binaries={}
    for name in STAGES:
        target=scratch/(name+(".exe" if os.name=="nt" else ""))
        sources=[name+".cpp"]
        if name=="quarter_cpu":
            sources.append("quarter_exact.cpp")
        if Path(compiler).stem.lower()=="cl":
            args=[compiler,"/nologo","/std:c++20","/O2","/EHsc","/openmp",*sources,"/Fe:"+str(target)]
        else:
            flags=["-fopenmp"] if threads>1 else []
            args=[compiler,"-std=c++20","-O3",*flags,*sources,"-o",target]
        run(args,scratch,env)
        binaries[name]=target
    return binaries,env


def group_checks(scratch,env):
    py=[sys.executable,"-I","-B","-O"]
    burnside,_=run([*py,"burnside.py"],scratch,env)
    need("2,897,206 projective orbits" in burnside,"wrong orbit count")
    design,_=run([*py,"check_cover.py"],scratch,env)
    need("distinct 11-sets" in design,"failed finite 3-design verification")
    # For an arbitrary erased 30-set, X is its intersection with a random
    # 11-block. These binomial moments follow from the verified 3-design.
    e1,e2,e3=(Fraction(comb(30,k)*comb(11,k),comb(44,k)) for k in (1,2,3))
    mean=6*e3+6*e2+e1-23*(2*e2+e1)+174*e1-432
    need(mean==Fraction(-6,43),"six-point anchor")
    print(burnside.strip(),flush=True)


def sha(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            h.update(block)
    return h.hexdigest()


def rank_intervals():
    # Fix the largest extra label. Subdivide its colex interval to obtain
    # independently restartable pieces. The join uses every common retained
    # label of that piece, reducing memory use on the large templates.
    for top in range(6,37):
        begin,end=comb(top,7),comb(top+1,7)
        for lo in range(begin,end,131072):
            yield lo,min(lo+131072,end)


def full_width(scratch,bins,env,threads):
    flags=scratch/"flags"
    run([bins["canonical_ranks"],14,flags,*SEEDS],scratch,env)
    total_ranks=total_inc=0
    for seed,expected,inc in zip(SEEDS,ORBIT_COUNTS,INCIDENCES):
        mask=flags/f"14-{seed}.bin"
        spec=scratch/f"quarter-{seed}.txt"
        quarters,_=run([sys.executable,"-I","-B","quarter_pattern_masks.py",seed],scratch,env)
        spec.write_text(quarters,encoding="ascii")
        bitmap=mask.read_bytes()
        need(len(bitmap)==comb(37,7) and set(bitmap)<= {0,1} and sum(bitmap)==expected,
             "canonical flags")
        seed_key=sha(Path(__file__))+sha(mask)+sha(spec)
        # Each interval fixes its top label, so the scanner's outer OpenMP
        # loop has one live iteration. Run independent intervals in parallel.
        shard_env=dict(env,OMP_NUM_THREADS="1")
        def check_interval(bounds):
            lo,hi=bounds
            active=bitmap.count(1,lo,hi)
            if not active:
                return 0,0
            receipt=scratch/f"rank-{seed}-{lo}-{hi}.json"
            if receipt.is_file():
                saved=json.loads(receipt.read_text())
                need(saved["key"]==seed_key,"incompatible saved rank receipt; use fresh scratch")
                out=saved["stdout"]
            else:
                out,_=run([bins["quarter_cpu"],seed,mask,spec,lo,hi],scratch,shard_env)
            match=re.search(r"^ranks (\d+) (\d+) active (\d+) all incidences (\d+) "
                            r"selected incidences (\d+) first-quarter cliques (\d+)$",out,re.M)
            need(match is not None,"incomplete CPU rank output")
            first,last,actual,all_lines,selected,cliques=map(int,match.groups())
            need((lo,hi,active,0)==(first,last,actual,cliques) and selected<=all_lines,"rank certificate")
            if not receipt.is_file():
                tmp=receipt.with_suffix(".tmp")
                tmp.write_text(json.dumps({"key":seed_key,"stdout":out}),encoding="utf-8")
                tmp.replace(receipt)
            return actual,selected
        # Joining before advancing to the next template keeps all shared
        # seed, bitmap and class-specification data immutable during work.
        with ThreadPoolExecutor(max_workers=threads) as workers:
            counts=list(workers.map(check_interval,rank_intervals()))
        counted=sum(active for active,_ in counts)
        incidences=sum(selected for _,selected in counts)
        need((counted,incidences)==(expected,inc),"incomplete template")
        total_ranks+=counted
        total_inc+=incidences
        print(f"template {seed}: {counted:,} canonical masks, {incidences:,} signed incidences",flush=True)
    print(f"{total_ranks:,} width-30 orbits, {total_inc:,} signed incidences, zero qualifying cliques",flush=True)
    return flags


def descent(scratch,bins,env,flags,threads):
    # Four templates cover all retained 15-sets, hence every larger retained set.
    out,_=run([bins["seven_cover"],15,4,0,42],scratch,env)
    need(len(re.findall(r"^covered anchor ",out,re.M))==42 and "all requested anchors covered" in out,
         "four-template covering search")
    for idx,seed in enumerate(SEEDS[:4]):
        mapped=scratch/f"mapped-{seed}.bin"
        run([bins["quarter_transport30"],idx,flags,"quarter-",mapped],scratch,env)
        run([bins["quarter_shadow"],12,"shadow-"+seed,mapped,14],scratch,env)
    supplements=[]
    for h in range(8,15):
        counts=GAPS.get(h,(0,0,0,0))
        out,code=run([bins["quarter_transport"],h,0,4,"shadow-","residual-"],scratch,env,(0,1))
        observed=re.findall(r"^seed (\w+) starts \d+ missing after transport (\d+) example",out,re.M)
        need(observed==[(seed,str(n)) for seed,n in zip(SEEDS,counts)] and code==int(any(counts)),
             "gap coverage")
        if h not in GAPS:
            continue
        paths=[f"residual-{seed}-{h}.txt" for seed in SEEDS[:4]]
        raw,_=run([bins["quarter_gap_orbits"],37-h,*paths],scratch,env)
        expected={8:(603,15719),9:(9,268),13:(4,471)}[h]
        rows=[line.split() for line in raw.splitlines()]
        need((len(rows),sum(int(row[1]) for row in rows))==expected,"gap orbit partition")
        saved=scratch/f"orbits-{h}.txt"
        saved.write_text(raw,encoding="ascii")
        supplements.append(saved)
    out,_=run([sys.executable,"-I","-B","quarter_supplement.py","--jobs",threads,
               bins["quarter_method_referee"],*supplements],scratch,env)
    for width,count in ((24,4),(28,9),(29,603)):
        need(re.search(fr"width {width} has \d+ raw masks, {count} one-basis and 0 two-basis",out),
             "supplementary clique check")
    print("616 residual orbits at smaller widths each have one fixed-label restoration",flush=True)


def upper_fiber(scratch,bins,env,controls):
    out,_=run([bins["upper_fiber"]],scratch,env)
    need("quarter cliques 2 eligible residuals 2 total bases 2" in out,"wrong size of witness fiber")
    bases={tuple(sorted(int(w,16) for w in line.split()[2:]))
           for line in out.splitlines() if line.startswith("basis ")}
    old=controls.paley_columns()
    retained={old[i] for i in controls.RETAINED}
    alt=set(int(w,16) for w in controls.ALTERNATE.split())
    expected={tuple(sorted(s-retained)) for s in (set(old),alt)}
    need(bases==expected,"the two reported completions differ from the literal witnesses")
    print("13,765 candidate lines for the thirteen retained columns; exactly two completed bases",flush=True)


def rigid_witness(controls):
    """Distinguish every row and column by its incident quartets of type 20."""
    columns=[int(w,16) for w in controls.ALTERNATE.split()]
    rows=[sum(((w>>i)&1)<<j for j,w in enumerate(columns)) for i in range(44)]
    for words in (columns,rows):
        incidence=[[0]*44 for _ in words]
        for a,b,c,d in combinations(range(44),4):
            value=44-2*(words[a]^words[b]^words[c]^words[d]).bit_count()
            if abs(value)==20:
                for i,j in combinations((a,b,c,d),2):
                    incidence[i][j]+=1
                    incidence[j][i]+=1
        signatures={tuple(sorted(row[:i]+row[i+1:])) for i,row in enumerate(incidence)}
        need(len(signatures)==44,"the quartet invariant did not distinguish every label")
    print("44 distinct row signatures and 44 distinct column signatures; two scalar signed automorphisms",
          flush=True)


def witness_orbit(controls):
    generators=controls.signed_projective_maps(controls.paley_columns())
    retained=sum(1<<i for i in controls.RETAINED)
    orbit={retained}
    pending=[retained]
    while pending:
        mask=pending.pop()
        for tables in generators:
            image=sum(table[(mask>>(8*j))&255] for j,table in enumerate(tables))
            if image not in orbit:
                orbit.add(image)
                pending.append(image)
    need(len(orbit)==39732,"wrong orbit size for the thirteen retained labels")
    print("39,732 distinct thirteen-column masks in the orbit of the two-completion witness",flush=True)


def verify(scratch,args):
    import importlib.util
    scratch.mkdir(parents=True,exist_ok=True)
    for name,src in SOURCES.items():
        (scratch/name).write_text(src,encoding="utf-8")
    path=scratch/"controls.py"
    spec=importlib.util.spec_from_file_location("paley_controls",path)
    controls=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(controls)
    controls.check_upper()
    rigid_witness(controls)
    witness_orbit(controls)
    controls.check_double_halves(not args.quick)
    group_checks(scratch,os.environ.copy())
    if args.quick:
        print("quick replay finished; the full threshold census was skipped",flush=True)
        return
    bins,env=compile_stages(scratch,args.threads)
    upper_fiber(scratch,bins,env,controls)
    small,_=run([sys.executable,"-I","-B","-O","fixed_width22.py"],scratch,env)
    need("22 extra lines in each" in small and "exactly 1,892 deletions of 22 columns have two restorations" in small,
         "width-22 support classification")
    print(small.strip(),flush=True)
    flags=full_width(scratch,bins,env,args.threads)
    descent(scratch,bins,env,flags,args.threads)
    print("the ordinary Paley-44 erasure threshold is 31",flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--quick",action="store_true",help="run only the small witness and orbit controls")
    p.add_argument("--threads",type=int,default=min(4,os.cpu_count() or 1))
    p.add_argument("--work",type=Path,help="keep generated binaries and completed width-30 rank receipts")
    args=p.parse_args()
    need(args.threads>=1,"positive thread count required")
    if args.work:
        verify(args.work.resolve(),args)
    else:
        with tempfile.TemporaryDirectory(prefix="paley44-") as tmp:
            verify(Path(tmp),args)


SOURCES = {
    "canonical_ranks.cpp": r'''// Produce one retained-set representative per PSL(2,43) orbit across templates.
// Usage: canonical_ranks [number retained] [scratch directory] [hex seed] ...
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using P=std::array<uint8_t,44>;
using Table=std::array<std::array<U,256>,5>;
constexpr U FULL=(U(1)<<44)-1,SMALL=(U(1)<<37)-1;
unsigned B[38][12]{};
void ok(bool x,const char*m){if(!x)throw std::runtime_error(m);}
inline U bit(int j){return U(1)<<j;}
inline unsigned rankof(U x){unsigned z=0,j=0;while(x){z+=B[std::countr_zero(x)][++j];x&=x-1;}return z;}
U image(U x,const P&p){U y=0;while(x){y|=bit(p[std::countr_zero(x)]);x&=x-1;}return y;}
U compact(U x,U outside){U y=0;int i=0;while(outside){U b=outside&-outside;if(x&b)y|=bit(i);outside^=b;++i;}return y;}
template<class F> void supers(U v,U free,int need,F& visit){
    if(!need){visit(v);return;}
    for(int m=std::popcount(free);m>=need;--m){
       U b=free&-free;free^=b;supers(v|b,free,need-1,visit);
    }
}
void table(Table& t,const std::vector<unsigned>& pos,const P&p){
    for(int j=0;j<5;j++){
        t[j][0]=0;
        for(int z=1;z<256;z++){unsigned i=8*j+std::countr_zero((unsigned)z);
            t[j][z]=t[j][z&(z-1)] | (i<pos.size()?bit(p[pos[i]]):0);}
    }
}
inline U convert(U x,const Table&t){return t[0][x&255]|t[1][(x>>8)&255]|
    t[2][(x>>16)&255]|t[3][(x>>24)&255]|t[4][(x>>32)&255];}
std::vector<P> group(){
    int inv[43]={};for(int i=1;i<43;i++)for(int j=1;j<43;j++)if(i*j%43==1)inv[i]=j;
    std::vector<P> g;
    auto add=[&](int a,int b,int c,int d){
       ok((a*d-b*c+43*43)%43==1,"nonunit determinant");
       P p{};p[0]=c?1+a*inv[c]%43:0;
       for(unsigned x=0;x<43;x++){int den=(c*x+d)%43;p[x+1]=den?1+(a*x+b)%43*inv[den]%43:0;}
       auto t=p;std::sort(t.begin(),t.end());for(int i=0;i<44;i++)ok(t[i]==i,"not a permutation");
       g.push_back(p);
    };
    for(int a=1;a<=21;a++)for(int b=0;b<43;b++)for(int c=0;c<43;c++)
        add(a,b,c,(1+b*c)%43*inv[a]%43);
    for(int b=1;b<=21;b++)for(int d=0;d<43;d++)add(0,b,43-inv[b],d);
    ok(g.size()==39732 && std::set<P>(g.begin(),g.end()).size()==g.size(),"PSL size");
    return g;
}
U fixedsets(const P&g,int n){
    U seen=0;
    std::array<U,45> a{};a[0]=1;
    for(int i=0;i<44;i++)if(!(seen&bit(i))){
       int x=i,len=0;do{seen|=bit(x);x=g[x];++len;}while(x!=i);
       for(int j=n;j>=len;j--)a[j]+=a[j-len];
    }
    return a[n];
}
#ifndef PALEY_PROJECTIVE_ACTION_ONLY
int main(int argc,char**argv){
    if(argc<4)return 2;
    int n=std::stoi(argv[1]),h=n-7;
    ok(h>=7&&h<=10,"retained size");
    for(int i=0;i<38;i++){B[i][0]=1;for(int j=1;j<=std::min(i,h);j++)
        B[i][j]=i==j?1:B[i-1][j]+B[i-1][j-1];}
    std::filesystem::path scratch=argv[2];std::filesystem::create_directories(scratch);
    std::vector<U> seeds;
    for(int i=3;i<argc;i++){U s=std::stoull(argv[i],nullptr,16);ok(std::popcount(s)==7&&(s&~FULL)==0,"seed");seeds.push_back(s);}
    const auto G=group();U expected=0;
    for(const auto&g:G)expected+=fixedsets(g,n);
    ok(expected%G.size()==0,"Burnside integrality");expected/=G.size();
    U total=0;
    P ident{};std::iota(ident.begin(),ident.end(),0);
    for(size_t j=0;j<seeds.size();j++){
        U s=seeds[j],outside=FULL^s;
        std::vector<unsigned> pos;for(int i=0;i<44;i++)if(outside&bit(i))pos.push_back(i);
        std::vector<uint8_t> active(B[37][h],1);
        Table absolute{};table(absolute,pos,ident);
        std::unordered_set<U> residues;
        for(size_t k=0;k<j;k++)for(const auto& g:G)residues.insert(compact(image(seeds[k],g),outside));
        ok(!residues.contains(0),"two templates have the same orbit");
        for(U r:residues){
           bool dominated=false;
           for(U a=(r-1)&r;a;a=(a-1)&r)if(residues.contains(a)){dominated=true;break;}
           if(dominated)continue;
           auto eliminate=[&](U v){active[rankof(v)]=0;};
           supers(r,SMALL^r,h-std::popcount(r),eliminate);
        }
        for(const auto&g:G){
           if(g==ident)continue;
           U r=compact(image(s,g),outside);
           ok(r,"template has a nontrivial stabilizer");
           P inverse{};for(int i=0;i<44;i++)inverse[g[i]]=i;
           Table trans{};table(trans,pos,inverse); U base=image(s,inverse);
           auto reduce=[&](U v){
              unsigned rank=rankof(v);
              if(active[rank] && (base|convert(v,trans))<(s|convert(v,absolute)))active[rank]=0;
           };
           supers(r,SMALL^r,h-std::popcount(r),reduce);
        }
        std::ostringstream name;name<<n<<"-"<<std::hex<<s<<".bin";
        std::ofstream out(scratch/name.str(),std::ios::binary);
        out.write(reinterpret_cast<const char*>(active.data()),active.size());ok(out.good(),"rank output");
        auto count=std::count(active.begin(),active.end(),uint8_t(1));total+=count;
        std::cout<<std::hex<<s<<std::dec<<" representatives "<<count<<" ranks "<<active.size()<<std::endl;
    }
    std::cout<<"retained "<<n<<" enumerated "<<total<<" Burnside "<<expected<<std::endl;
    ok(total==expected,"templates do not give exactly one representative per orbit");
    return 0;
}
#endif
''',
    "quarter_cpu.cpp": r'''// CPU replay of the canonical width-30 selected-quarter exclusion, C++20.
// Arguments: seed-hex flag-file quarter-file first-rank end-rank.
// Link quarter_exact.cpp. An inconclusive quarter is printed for checking
// with the complete-basis search even when the maximal clique is witnessed.
#define PALEY_PROJECTIVE_ACTION_ONLY
#include "canonical_ranks.cpp"
#include <chrono>
#include <unordered_map>
extern "C" int paley_target_clique(const U*,int,int,int*);

constexpr unsigned total_ranks=10295472;
using Triple=std::array<unsigned,5>;
struct Candidate {U word,free,classes;};
struct Stats {U ranks=0,all=0,selected=0,positives=0;};
struct Search {
    U seed,common=SMALL;
    unsigned first,last;
    std::array<U,44> col{},row{};
    std::array<U,64> qmask{};
    std::array<Triple,64> spec{};
    std::array<std::array<std::array<U,256>,6>,3> signs_lut{};
    U s_mask=0,t_mask=0;
    std::vector<unsigned> pos;
    std::vector<unsigned> active_prefix;
    std::vector<Candidate> lines;
    Stats stats;
    static U next(U v){U b=v&-v,t=v+b;return t|(((v^t)/b)>>2);}
    static U unrank(unsigned r,int count){U v=0;for(int p=36;count;--p,--count){
        while(B[p][count]>r)--p;v|=bit(p);r-=B[p][count];
    }return v;}
    Search(U seed_,const char* flags,const char* quarters,unsigned lo,unsigned hi)
       :seed(seed_),first(lo),last(hi),active_prefix(total_ranks+1){
        ok(std::popcount(seed)==7&&!(seed&~FULL)&&lo<hi&&hi<=total_ranks,"arguments");
        for(int i=0;i<38;i++){B[i][0]=1;for(int k=1;k<=std::min(i,7);k++)B[i][k]=i==k?1:B[i-1][k]+B[i-1][k-1];}
        ok(B[37][7]==total_ranks,"rank calibration");
        for(int j=0;j<44;j++)if(!(seed&bit(j)))pos.push_back(j);
        std::ifstream f(flags,std::ios::binary);std::vector<uint8_t> mask(total_ranks);
        f.read((char*)mask.data(),mask.size());ok(f.good(),"flags path");
        U held=unrank(lo,7);
        for(unsigned r=0;r<total_ranks;r++){
            ok(mask[r]<=1,"flag outside binary range");
            const bool live=r>=lo&&r<hi&&mask[r];
            active_prefix[r+1]=active_prefix[r]+live;
            if(r>=lo&&r<hi){if(live)common&=held;held=next(held);}
        }
        bool square[43]{};for(int x=1;x<43;x++)square[x*x%43]=true;
        for(int j=0;j<44;j++)for(int i=1;i<44;i++)
            if(j==0||(i!=j&&!square[(43+i-j)%43])){col[j]|=bit(i);row[i]|=bit(j);}
        for(int i=0;i<44;i++)for(int j=0;j<i;j++)ok(std::popcount(col[i]^col[j])==22,"original Gram");
        std::ifstream input(quarters);std::unordered_map<U,int>want;
        for(int i=0;i<64;i++){
            input>>std::hex>>qmask[i];ok(!input.fail()&&std::popcount(qmask[i])==11&&!(qmask[i]&~SMALL),"bad quarter");
            ok(want.emplace(qmask[i],i).second,"duplicate old quarter");
            spec[i].fill(255);
        }
        for(unsigned a=0;a<44;a++)for(unsigned b=a+1;b<44;b++)for(unsigned c=b+1;c<44;c++){
            U x=row[a]^row[b],y=row[a]^row[c];
            for(unsigned s=0;s<2;s++)for(unsigned t=0;t<2;t++){
                U q=(s?x:FULL^x)&(t?y:FULL^y);
                if(q&seed)continue;
                auto it=want.find(compact(q,FULL^seed));
                if(it!=want.end())spec[it->second]={a,b,c,s,t};
            }
        }
        std::array<std::array<U,44>,3> masks{};
        for(int j=0;j<64;j++){
            auto v=spec[j];ok(v[0]<44,"quarter has no sign pattern");
            for(int a=0;a<3;a++)masks[a][v[a]]|=bit(j);
            if(v[3])s_mask|=bit(j);if(v[4])t_mask|=bit(j);
        }
        for(int a=0;a<3;a++)for(int k=0;k<6;k++)for(unsigned v=1;v<256;v++){
            unsigned i=8*k+std::countr_zero(v);
            signs_lut[a][k][v]=signs_lut[a][k][v&(v-1)]|(i<44?masks[a][i]:0);
        }
    }
    U classes(U word)const{
        std::array<U,3> z{};
        for(int k=0;k<6;k++){unsigned v=(word>>(8*k))&255;
            for(int a=0;a<3;a++)z[a]|=signs_lut[a][k][v];
        }
        return ~((z[0]^z[1]^s_mask)|(z[0]^z[2]^t_mask));
    }
    void generate(){
        if(!active_prefix.back())return;
        U fixed=seed;
        for(int j=0;j<37;j++)if(common&bit(j))fixed|=bit(pos[j]);
        std::vector<int> ix;for(int i=0;i<44;i++)if(fixed&bit(i))ix.push_back(i);
        ok(ix.size()>=7&&ix.size()<=14,"fixed support size");
        U g=col[ix[0]],split=g^col[ix[1]];ok(std::popcount(split)==22,"balanced split");
        const std::array<U,2> halves{FULL^split,split};
        struct Record {U key,word;};
        std::vector<Record> sides[2];
        for(int side=0;side<2;side++){
            std::vector<unsigned> labels;for(int i=0;i<44;i++)if(halves[side]&bit(i))labels.push_back(i);
            Table lift{};P identity{};std::iota(identity.begin(),identity.end(),0);table(lift,labels,identity);
            std::vector<U> relative;for(unsigned j=2;j<ix.size();j++)relative.push_back(compact(col[ix[j]]^g,halves[side]));
            for(U w=(bit(11)-1);w<bit(22);w=next(w)){
                if(!side&&(w&1))continue;
                U key=0;
                for(U v:relative){unsigned dist=std::popcount(w^v);key=(key<<5)|(side?22-dist:dist);}
                sides[side].push_back({key,convert(w,lift)});
            }
            std::sort(sides[side].begin(),sides[side].end(),[](const Record&a,const Record&b){return a.key<b.key;});
        }
        std::unordered_set<U> trade_support;
        for(int i=0;i<44;i++)for(int j=0;j<i;j++){U diff=row[i]^row[j];
            trade_support.insert(diff);trade_support.insert(FULL^diff);}
        ok(trade_support.size()==1892,"distinct switching halves");
        std::array<std::array<U,256>,6> packed{};
        for(int b=0;b<6;b++)for(unsigned z=1;z<256;z++){
            unsigned i=8*b+std::countr_zero(z);
            packed[b][z]=packed[b][z&(z-1)]|(i<44&&!(seed&bit(i))?bit(std::popcount((FULL^seed)&(bit(i)-1))):0);
        }
        size_t i=0,j=0;U joins=0;
        while(i<sides[0].size()&&j<sides[1].size()){
            auto k=sides[0][i].key,l=sides[1][j].key;
            if(k<l){++i;continue;}if(l<k){++j;continue;}
            size_t ie=i+1,je=j+1;
            while(ie<sides[0].size()&&sides[0][ie].key==k)++ie;
            while(je<sides[1].size()&&sides[1][je].key==k)++je;
            joins+=(ie-i)*(je-j);
            for(size_t u=i;u<ie;u++)for(size_t v=j;v<je;v++){
                U word=g^sides[0][u].word^sides[1][v].word,support=0;
                for(int c=0;c<44;c++)if(std::popcount(word^col[c])!=22)support|=bit(c);
                int w=std::popcount(support);
                if(w<2||w>30||(w==22&&trade_support.contains(support)))continue;
                ok(!(support&fixed),"joined word violates a fixed equation");
                U free=0,orth=FULL^support;
                for(int b=0;b<6;b++)free|=packed[b][(orth>>(8*b))&255];
                lines.push_back({word,free,classes(word)});
            }
            i=ie;j=je;
        }
        std::cout<<"fixed "<<ix.size()<<" joins "<<joins<<" nonswitched candidates "<<lines.size()<<std::endl;
    }
    bool active(unsigned start,unsigned end)const{return active_prefix[end]!=active_prefix[start];}
    void visit(U held,unsigned rank,int maxpos,int left,const std::vector<unsigned>& pool,Stats& out)const{
        for(int p=left-1;p<maxpos;p++){
            unsigned a=rank+B[p][left],b=rank+B[p+1][left];
            if(!active(a,b))continue;
            U bitp=bit(p),newheld=held|bitp;
            if(left>1){
                std::vector<unsigned> child;child.reserve(pool.size()/2);
                for(unsigned id:pool)if(lines[id].free&bitp)child.push_back(id);
                visit(newheld,a,p,left-1,child,out);
                continue;
            }
            int ix=0,best=12;
            for(int j=0;j<64;j++){int w=std::popcount(qmask[j]&newheld);
                if(w<best){best=w;ix=j;if(!w)break;}}
            std::vector<U> words;
            for(unsigned id:pool)if(lines[id].free&bitp){
                ++out.all;if(lines[id].classes&bit(ix))words.push_back(lines[id].word);
            }
            ++out.ranks;out.selected+=words.size();
            std::array<int,44> ans{};
            int positive=paley_target_clique(words.data(),int(words.size()),11-best,ans.data());
            ok(positive>=0,"exact clique verifier error");
            if(positive){++out.positives;
                #pragma omp critical
                {std::cout<<"quarter clique at rank "<<a<<" target "<<11-best<<std::endl;}
            }
        }
    }
    void run(){
        generate();
        #pragma omp parallel for schedule(dynamic,1)
        for(int p=6;p<37;p++){
            unsigned a=B[p][7],b=B[p+1][7];
            if(!active(a,b))continue;
            std::vector<unsigned> pool;
            for(unsigned i=0;i<lines.size();i++)if(lines[i].free&bit(p))pool.push_back(i);
            Stats local;visit(bit(p),a,p,6,pool,local);
            #pragma omp critical
            {stats.ranks+=local.ranks;stats.all+=local.all;stats.selected+=local.selected;stats.positives+=local.positives;}
        }
        ok(stats.ranks==active_prefix.back(),"canonical rank accounting");
        std::cout<<"ranks "<<first<<" "<<last<<" active "<<stats.ranks<<" all incidences "<<stats.all
                 <<" selected incidences "<<stats.selected<<" first-quarter cliques "<<stats.positives<<std::endl;
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    Search s(std::stoull(argv[1],nullptr,16),argv[2],argv[3],std::stoul(argv[4]),std::stoul(argv[5]));
    s.run();
    return s.stats.positives?1:0;
}
''',
    "quarter_exact.cpp": r'''// Optional CPU exact target-clique search for an individual signed line set.
// Compile as C++20 shared library; the Python implementation needs no compiler.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <vector>
#if defined(_WIN32)
#define EXPORTED extern "C" __declspec(dllexport)
#else
#define EXPORTED extern "C"
#endif
using Word=std::uint64_t;
using Set=std::vector<Word>;

struct CliqueSearch {
    int n,pitch;
    std::vector<Word> graph;
    std::vector<int> answer;
    explicit CliqueSearch(const Word *lines,int size):n(size),pitch((size+63)/64),graph(size*pitch){
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            if(std::popcount(lines[i]^lines[j])!=22)continue;
            graph[i*pitch+j/64]|=Word(1)<<(j%64);
            graph[j*pitch+i/64]|=Word(1)<<(i%64);
        }
    }
    bool solve(Set available,int need){
        if(need==0)return true;
        int count=0;for(Word w:available)count+=std::popcount(w);
        if(count<need)return false;
        std::vector<int> order,bound;
        order.reserve(count);bound.reserve(count);
        Set remaining=available,bag(pitch);
        for(int color=1;int(order.size())<count;color++){
            bag=remaining;
            for(int j=0;j<pitch;j++)while(bag[j]){
                int b=std::countr_zero(bag[j]),v=64*j+b;
                Word bit=Word(1)<<b;
                bag[j]^=bit;remaining[j]^=bit;
                order.push_back(v);bound.push_back(color);
                for(int t=j;t<pitch;t++)bag[t]&=~graph[v*pitch+t];
            }
        }
        Set subset(pitch);
        for(int i=count-1;i>=0;i--){
            if(bound[i]<need)return false;
            int v=order[i];
            for(int w=0;w<pitch;w++)subset[w]=available[w]&graph[v*pitch+w];
            if(solve(subset,need-1)){answer.push_back(v);return true;}
            available[v/64]&=~(Word(1)<<(v%64));
        }
        return false;
    }
};
EXPORTED int paley_target_clique(const Word *lines,int n,int q,int *indices){
    if(n<0||q<0||n>16384)return -1;
    if(!q)return 1;
    if(n<q)return 0;
    CliqueSearch solver(lines,n);
    Set available(solver.pitch,~Word(0));
    if(n%64)available.back()=(Word(1)<<(n%64))-1;
    if(!solver.solve(available,q))return 0;
    if(int(solver.answer.size())!=q)return -1;
    std::copy(solver.answer.begin(),solver.answer.end(),indices);
    return 1;
}
''',
    "seven_cover.cpp": r'''// Certify that each retained k-set contains a member of finitely many 7-set orbits.
// The separately checked 11-block three-design supplies the six-point anchors.
// Compile with C++20. Arguments: k, number of 7-orbits, optional start/end anchors.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using U=std::uint64_t;
using Graph=std::array<U,38>;
constexpr U inner=(U(1)<<38)-1;
constexpr U full=(U(1)<<44)-1;
U bit(int i){return U(1)<<i;}
void check(bool test,const char *msg){if(!test)throw std::runtime_error(msg);}
std::array<std::array<int,7>,39> choose{};
int offset[4]={0,1,39,742};
int index(U m){
    int j=0,rank=0;
    while(m){int pos=std::countr_zero(m);m &= m-1;rank+=choose[pos][++j];}
    return offset[j]+rank;
}
struct Perm{
    std::array<std::array<U,256>,6> table{};
    Perm(const std::array<int,44>& p){
        for(int j=0;j<6;++j)for(int v=1;v<256;v++){
            int i=8*j+std::countr_zero((unsigned)v);
            table[j][v]=table[j][v&(v-1)] | (i<44?bit(p[i]):0);
        }
    }
    U operator()(U v)const{
        U x=0;for(int j=0;j<6;++j){x|=table[j][v&255];v>>=8;}return x;
    }
};
struct Cover{
   int need;
   Graph start;
   std::vector<Graph> forbid;
   std::unordered_set<U> edges;
   U free=inner,witness=0;
   U anchor;
   std::array<U,38> absolute{};
   std::ofstream *misses;
   std::uint64_t nodes=0,leaves=0;
   Cover(U t,int k,const std::vector<U>& orbit,std::ofstream *all_misses=nullptr):
        need(k-6),forbid(742+8436),anchor(t),misses(all_misses){
        std::array<int,44> p{};int u=0;
        for(int i=0;i<44;i++)if(!(t&bit(i))){absolute[u]=bit(i);p[i]=u++;}
        check(u==38,"anchor size");Perm compress(p);
        edges.reserve(orbit.size());
        for(U e:orbit){
            U v=compress(e&~t);
            check(v,"seven-set inside a six-anchor");
            if(std::has_single_bit(v))free&=~v;
            edges.insert(v);
        }
        for(U v:edges){
            if ((v&~free)||std::popcount(v)>5)continue;
            for(U a=v;a;){
                int i=std::countr_zero(a);a&=a-1;
                for(U b=a;b;b&=b-1){
                    int j=std::countr_zero(b);
                    auto &g=forbid[index(v^bit(i)^bit(j))];
                    g[i]|=bit(j);g[j]|=bit(i);
                }
            }
        }
        for(int i=0;i<38;++i)start[i]=free&~bit(i)&~forbid[0][i];
   }
   bool actual(U picked){
       ++leaves;
       for(U sub=picked;sub;sub=(sub-1)&picked)
           if(edges.contains(sub))return false;
       witness=picked;
       if(misses){
           U labels=anchor;
           for(U m=picked;m;m&=m-1)labels|=absolute[std::countr_zero(m)];
           (*misses)<<std::hex<<labels<<'\n';
           return false;
       }
       return true;
   }
   bool clique(U picked,U free_now,int remain,const Graph& g){
       if(remain==0)return actual(picked);
       while(std::popcount(free_now)>=remain){
           int i=std::countr_zero(free_now);free_now &=free_now-1;
           if(clique(picked|bit(i),free_now&g[i],remain-1,g))return true;
       }
       return false;
   }
   bool search(U picked,U avail,int rem,const Graph& g){
       ++nodes;
       if(std::popcount(picked)==3)return clique(picked,avail,rem,g);
       while(std::popcount(avail)>=rem){
           int i=std::countr_zero(avail);avail &=avail-1;
           U next=avail&g[i];
           if(std::popcount(next)<rem-1)continue;
           Graph ng=g;
           for(U sub=picked;;sub=(sub-1)&picked){
               const auto &cut=forbid[index(sub|bit(i))];
               for(U w=next;w;w&=w-1){int j=std::countr_zero(w);ng[j]&=~cut[j];}
               if(!sub)break;
           }
           if(search(picked|bit(i),next,rem-1,ng))return true;
       }
       return false;
   }
};
int main(int argc,char**argv){
    if(argc<3)return 2;
    int k=std::atoi(argv[1]),n_orbits=std::atoi(argv[2]);
    int lo=argc>3?std::atoi(argv[3]):0,hi=argc>4?std::atoi(argv[4]):42;
    std::ofstream misses;
    bool collect=(argc>5 && std::string(argv[5])!="-");
    if(collect){misses.open(argv[5]);check(misses.good(),"counterexample output");}
    check(k>=14&&k<=18&&n_orbits>0&&n_orbits<=128,"arguments");
    for(int n=0;n<=38;n++){choose[n][0]=1;for(int j=1;j<=6&&j<=n;j++)
        choose[n][j]=n==j?1:choose[n-1][j]+choose[n-1][j-1];}
    std::array<int,44> tr{},iv{};
    tr[0]=0; iv[0]=1;iv[1]=0;
    for(int i=0;i<43;++i){
        tr[i+1]=1+(i+1)%43;
        if(i){int j=1;while(i*j%43!=42)++j;iv[i+1]=j+1;}
    }
    Perm g(tr),h(iv);
    std::vector<U> collected;
    std::set<U> seeds;
    std::unordered_set<U> all;
    U state=123456789;
    for(int j=0;j<n_orbits;++j){
        U s=0;
        while(std::popcount(s)<7){
            state^=state>>12;state^=state<<25;state^=state>>27;
            s|=bit((state*2685821657736338717ULL)%44);
        }
        if(argc>6 && j==n_orbits-1) {
            s=std::stoull(argv[6],nullptr,16);
            check(std::popcount(s)==7 && !(s&~full) && !all.contains(s),"invalid final seed");
        }
        if(all.contains(s)){--j;continue;}
        seeds.insert(s);
        std::size_t begin=collected.size(); collected.push_back(s);all.insert(s);
        for(std::size_t i=begin;i<collected.size();++i){
            U v=collected[i];
            for(U w:{g(v),h(v)})if(all.insert(w).second)collected.push_back(w);
        }
        std::cout<<"seed "<<j<<" "<<std::hex<<s<<std::dec<<" orbit "<<collected.size()-begin<<"\n";
    }
    const std::array<int,11>B={0,1,33,38,23,39,2,18,3,8,40};
    std::set<unsigned> types;
    for(unsigned m=0;m<2048;++m)if(std::popcount(m)==6){
        unsigned canon=m;for(int j=1;j<11;++j)canon=std::min(canon,((m<<j)|(m>>(11-j)))&2047U);
        types.insert(canon);
    }
    check(types.size()==42,"anchor orbit count");
    int label=0;
    for(auto mask:types){
        if(label>=lo&&label<hi){
            U t=0;for(int i=0;i<11;i++)if(mask&(1U<<i))t|=bit(B[i]);
            Cover c(t,k,collected,collect?&misses:nullptr);
            if(c.search(0,c.free,c.need,c.start)){
                U out=t;int j=0;for(int i=0;i<44;i++)if(!(t&bit(i))){if(c.witness&bit(j))out|=bit(i);++j;}
                check(std::popcount(out)==k,"bad answer");
                for(U e:collected)check((e&out)!=e,"false witness");
                std::cout<<"uncovered "<<std::hex<<out<<std::dec<<" anchor "<<label<<std::endl;
                return 1;
            }
            std::cout<<(collect?"scanned anchor ":"covered anchor ")<<label<<" nodes "<<c.nodes<<" candidates "<<c.leaves<<std::endl;
        }
        ++label;
    }
    std::cout<<(collect?"all missing masks emitted":"all requested anchors covered")<<std::endl;
    return 0;
}
''',
    "quarter_transport30.cpp": r'''// Transport canonical width-30 negative quarter witnesses to raw retained
// fourteen-sets of one of the first four templates. The output records the
// 37-bit local quarter mask at every rank, to support downward exclusions.
#define PALEY_PROJECTIVE_ACTION_ONLY
#include "canonical_ranks.cpp"
constexpr std::array<U,5> donor_seeds{
    0x20805040009,0x42200024410,0x20043008c00,0x44602002200,0x200c18006
};
std::string hexseed(U x){std::ostringstream s;s<<std::hex<<x;return s.str();}
U unrank7(unsigned r){
    U mask=0;
    for(int p=36,h=7;h;--h,--p){while(B[p][h]>r)--p;mask|=bit(p);r-=B[p][h];}
    return mask;
}
U next7(U x){U b=x&-x,t=x+b;return t|(((x^t)/b)>>2);}
struct Donor{
    std::vector<uint8_t> index;
    std::array<U,64> absolute{};
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int which=std::stoi(argv[1]);ok(which>=0&&which<4,"target template");
    std::filesystem::path flags_dir=argv[2];
    for(int i=0;i<38;i++){B[i][0]=1;for(int j=1;j<=std::min(i,7);j++)B[i][j]=i==j?1:B[i-1][j]+B[i-1][j-1];}
    const unsigned n=B[37][7];const auto G=group();std::vector<P> inv(G.size());
    for(unsigned k=0;k<G.size();k++)for(int j=0;j<44;j++)inv[k][G[k][j]]=j;
    P identity{};std::iota(identity.begin(),identity.end(),0);
    U target=donor_seeds[which],outside=FULL^target;
    std::vector<unsigned> pos;for(int i=0;i<44;i++)if(outside&bit(i))pos.push_back(i);
    Table target_absolute{};table(target_absolute,pos,identity);
    std::vector<U> witness(n);
    std::size_t assigned=0;
    for(U seed:donor_seeds){
        if(assigned==n)break;
        U other=FULL^seed;
        std::ifstream flagfile(flags_dir/("14-"+hexseed(seed)+".bin"),std::ios::binary);
        Donor donor;donor.index.resize(n);
        flagfile.read((char*)donor.index.data(),n);ok(flagfile.good(),"canonical flags");
        std::ifstream spec(std::string(argv[3])+hexseed(seed)+".txt");
        std::vector<unsigned> donor_pos;for(int i=0;i<44;i++)if(other&bit(i))donor_pos.push_back(i);
        Table lift{};table(lift,donor_pos,identity);
        std::array<U,64> compact_quarters;
        for(int j=0;j<64;j++){
            U q=0;spec>>std::hex>>q;ok(!spec.fail()&&std::popcount(q)==11&&(q&~SMALL)==0,"quarter specification");
            compact_quarters[j]=q;donor.absolute[j]=convert(q,lift);
        }
        U held=unrank7(0);
        for(unsigned r=0;r<n;r++,held=next7(held)){
            if(!donor.index[r]){donor.index[r]=255;continue;}
            ok(donor.index[r]==1,"nonbinary canonical flag");
            int best=12;
            for(int j=0;j<64;j++){
                int score=std::popcount(held&compact_quarters[j]);
                if(score<best){donor.index[r]=j;best=score;if(!best)break;}
            }
        }
        for(unsigned k=0;k<G.size();k++){
            if(assigned==n)break;
            U required=compact(image(seed,G[k]),outside);
            P to_relative{};
            for(int i=0;i<44;i++){
                unsigned a=inv[k][i];
                to_relative[i]=(other&bit(a))?std::popcount(other&(bit(a)-1)):63;
            }
            Table move{};table(move,pos,to_relative);
            U base=compact(image(target,inv[k]),other);
            std::array<U,64> mapped{};
            for(int j=0;j<64;j++)mapped[j]=compact(image(donor.absolute[j],G[k]),outside);
            auto visit=[&](U extension){
                unsigned t=rankof(extension);if(witness[t])return;
                U donor_held=base|(convert(extension,move)&SMALL);
                unsigned r=rankof(donor_held);ok(r<n,"donor rank range");
                uint8_t q=donor.index[r];if(q>=64)return;
                U original=target|convert(extension,target_absolute);
                ok(image(original,inv[k])==(seed|convert(donor_held,lift)),"full transporter equality");
                U mask=mapped[q];ok(mask,"lost all eleven quarter labels");
                witness[t]=mask;++assigned;
            };
            supers(required,SMALL^required,7-std::popcount(required),visit);
        }
        std::cout<<"donor "<<hexseed(seed)<<" cumulative assigned "<<assigned<<std::endl;
    }
    ok(assigned==n,"stored witness missing at some raw 14-set");
    std::ofstream out(argv[4],std::ios::binary);
    out.write((char*)witness.data(),witness.size()*sizeof(U));ok(out.good(),"quarter mask output");
}
''',
    "quarter_shadow.cpp": r'''// Propagate a checked width-29 class-clique exclusion to suberasures.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <string>
#include <stdexcept>
#include <limits>
#include <unordered_map>
#include <vector>
using U=std::uint64_t;
using Count=std::uint64_t;
using Index=std::uint32_t;
U choose[38][16]{};
std::vector<U> Q;
U unrank(U rank,int h){
    U bits=0;
    for(int pos=36;h;--h,--pos){
        while(choose[pos][h]>rank)--pos;
        bits|=1ULL<<pos;
        rank-=choose[pos][h];
    }
    return bits;
}
U nextset(U x){U bit=x&-x, t=x+bit;return t|(((x^t)/bit)>>2);}
auto chooseq(U set){
    unsigned char best=0,score=12;
    for(unsigned char i=0;i<64;i++){
        int w=std::popcount(set&Q[i]);
        if(w<score){score=w;best=i;if(!w)break;}
    }
    return best;
}
U rankset(U set){
    U n=0;int j=0;
    while(set){n+=choose[std::countr_zero(set)][++j];set&=set-1;}
    return n;
}

template<class Visit>
bool any_parent(U subset,U rank,int h,Visit&& visit){
    U bits=subset;
    int j=63-std::countl_zero(bits);
    U parent_rank=rank-choose[j][h];
    for(int pos=h-1;;--pos){
        if(visit(j,parent_rank))return true;
        if(!pos)return false;
        bits^=1ULL<<j;
        int k=63-std::countl_zero(bits);
        parent_rank+=choose[j][pos]-choose[k][pos];j=k;
    }
}

template<class Label>
int jump_from_twelve(const std::vector<Label>& previous,int h,const char *prefix){
    constexpr Label missing=std::numeric_limits<Label>::max();
    U n=choose[37][h],failed=0;
    std::vector<unsigned char> bitmap((n+7)/8);
    constexpr U chunk=1<<15;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:failed)
    for(int block=0;block<int((n+chunk-1)/chunk);block++){
        U first=U(block)*chunk,end=std::min(n,first+chunk),set=unrank(first,h);
        for(U i=first;i<end;i++,set=nextset(set)){
            auto qualifies=[&](U r,U dropped){Label l=previous[r];
                return l!=missing && !(Q[l]&dropped);};
            bool covered=any_parent(set,i,h,[&](int a,U r){
                if(h==13)return qualifies(r,1ULL<<a);
                return any_parent(set^(1ULL<<a),r,h-1,[&](int b,U rr){
                    return b<a && qualifies(rr,(1ULL<<a)|(1ULL<<b));
                });
            });
            if(covered)bitmap[i/8]|=1U<<(i%8);
            else failed++;
        }
    }
    std::ofstream out(std::string(prefix)+"-"+std::to_string(h)+".bin",std::ios::binary);
    out.write((const char*)bitmap.data(),bitmap.size());if(!out)return 4;
    std::cout<<"jump extra "<<h<<" eligible "<<n<<" inherited "<<n-failed<<" gaps "<<failed<<std::endl;
    return 0;
}

template<class Label>
int descend(int start_h,int last,const char *prefix,std::vector<Label> previous,int jump=0){
    constexpr Label missing=std::numeric_limits<Label>::max();
    constexpr Index chunk=1<<16;
    for(int h=start_h+1;h<=last;h++){
        Index n=static_cast<Index>(choose[37][h]);std::vector<Label> current(n,missing);
        Count failed=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:failed)
        for(int block=0;block<(int)((n+chunk-1)/chunk);block++){
            Index start=Index(block)*chunk,stop=std::min(start+chunk,n);
            U subset=unrank(start,h);
            for(Index r=start;r<stop;++r,subset=nextset(subset)){
                U bits=subset;
                int j=63-std::countl_zero(bits);
                U next_rank=r-choose[j][h];
                for(int pos=h-1;;--pos){
                    if((r%1000003)==0 && rankset(subset^(1ULL<<j))!=next_rank)std::abort();
                    Label iq=previous[next_rank];
                    if(iq!=missing && !(Q[iq]&(1ULL<<j))){current[r]=iq;break;}
                    if(!pos){++failed;break;}
                    bits^=1ULL<<j;
                    int k=63-std::countl_zero(bits);
                    next_rank+=choose[j][pos]-choose[k][pos];j=k;
                }
            }
        }
        std::cout<<"retained extra "<<h<<" eligible "<<n<<" inherited "<<n-failed<<" gaps "<<failed<<std::endl;
        if(prefix){
            std::vector<unsigned char> bitmap((n+7)/8);
            #pragma omp parallel for
            for(int j=0;j<(int)bitmap.size();j++){
                unsigned char val=0;
                for(int k=0;k<8&&8ULL*j+k<n;k++)if(current[8ULL*j+k]!=missing)val|=1U<<k;
                bitmap[j]=val;
            }
            std::ofstream out(std::string(prefix)+"-"+std::to_string(h)+".bin",std::ios::binary);
            out.write((const char*)bitmap.data(),bitmap.size());
            if(!out)return 4;
        }
        if(failed){int ct=0;for(Index r=0;r<n&&ct<5;r++)if(current[r]==missing){
            std::cout<<" gap rank "<<r<<" held "<<std::hex<<unrank(r,h)<<std::dec<<"\n";++ct;
        }}
        current.swap(previous);
    }
    if(jump){
        if(last!=12||!prefix)return 8;
        for(int h=13;h<=jump;h++)if(jump_from_twelve(previous,h,prefix))return 4;
    }
    return 0;
}

int main(int argc,char**argv){
    int last=argc>1?std::atoi(argv[1]):9;
    if(last<8||last>12)return 2;
    int jump=argc>4?std::atoi(argv[4]):0;
    if(jump && (last!=12||jump<13||jump>14))return 2;
    for(int i=0;i<38;i++){
        choose[i][0]=1;
        for(int j=1;j<=std::min(i,std::max(last,jump));j++)choose[i][j]=i==j?1:choose[i-1][j]+choose[i-1][j-1];
    }
    const char*prefix=argc>2?argv[2]:nullptr;
    if(argc>3){
        std::ifstream file(argv[3],std::ios::binary);
        std::vector<U> raw(choose[37][7]);
        file.read((char*)raw.data(),raw.size()*sizeof(U));if(!file)return 5;
        std::vector<std::uint16_t> previous(raw.size());
        std::unordered_map<U,std::uint16_t> lookup;
        for(unsigned r=0;r<raw.size();r++){
            U value=raw[r];if(!value||std::popcount(value)>11||(value>>37))return 6;
            if(!lookup.contains(value)){
                if(Q.size()>=65535)return 7;
                lookup.emplace(value,static_cast<std::uint16_t>(Q.size()));Q.push_back(value);
            }
            previous[r]=lookup.at(value);
        }
        std::cout<<"distinct transported masks "<<Q.size()<<std::endl;
        return descend(7,last,prefix,std::move(previous),jump);
    }
    Q.resize(64);
    for(auto &q:Q)if(!(std::cin>>std::hex>>q)||std::popcount(q)!=11||(q>>37)!=0)return 3;
    std::vector<unsigned char> previous(choose[37][8]);
    constexpr Index chunk=1<<16;
    Index n=static_cast<Index>(previous.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int block=0;block<(int)((n+chunk-1)/chunk);block++){
        Index start=Index(block)*chunk,stop=std::min(start+chunk,n);
        U subset=unrank(start,8);
        for(Index r=start;r<stop;++r,subset=nextset(subset))previous[r]=chooseq(subset);
    }
    return descend(8,last,prefix,std::move(previous));
}
''',
    "quarter_transport.cpp": r'''#define PALEY_PROJECTIVE_ACTION_ONLY
#include "canonical_ranks.cpp"
#include <unordered_map>
constexpr std::array<U,4> templates{0x20805040009,0x42200024410,0x20043008c00,0x44602002200};
struct Project {unsigned seed,perm;};
U binom[38][16]{};
U rk(U x){U r=0;int t=0;while(x){r+=binom[std::countr_zero(x)][++t];x&=x-1;}return r;}
U unrank0(U r,int h){U v=0;for(int p=36;h;--h,--p){while(binom[p][h]>r)--p;v|=bit(p);r-=binom[p][h];}return v;}
U next0(U x){U b=x&-x,t=b+x;return t|(((x^t)/b)>>2);}
int main(int argc,char**args){
    if(argc<5)return 2;
    int h=std::atoi(args[1]),first=std::atoi(args[2]),stop=std::atoi(args[3]);
    ok(h>=8&&h<=14 && 0<=first && first<=stop && stop<=4,"width or template indices");
    for(int i=0;i<38;i++){binom[i][0]=1;for(int j=1;j<=std::min(i,h);j++)binom[i][j]=i==j?1:binom[i-1][j]+binom[i-1][j-1];}
    U n=binom[37][h];
    std::vector<std::vector<uint8_t>> yes;
    for(U s:templates){
        std::ostringstream path;path<<args[4]<<std::hex<<s<<"-"<<std::dec<<h<<".bin";
        std::ifstream f(path.str(),std::ios::binary);
        yes.emplace_back((n+7)/8);
        f.read((char*)yes.back().data(),yes.back().size());ok(f.good(),"shadow bit file");
    }
    auto g=group();std::vector<P>inv(g.size());
    for(unsigned k=0;k<g.size();k++)for(int i=0;i<44;i++)inv[k][g[k][i]]=i;
    bool complete=true;
    for(int old=first;old<stop;old++){
        U s=templates[old],outside=FULL^s;
        std::unordered_map<U,std::vector<Project>> by;
        for(int t=0;t<4;t++)for(unsigned k=0;k<g.size();k++){
            U r=compact(image(templates[t],g[k]),outside);
            by[r].push_back(Project{unsigned(t),k});
        }
        Table ab{};P id{};std::iota(id.begin(),id.end(),0);std::vector<unsigned>pos;
        for(int j=0;j<44;j++)if(outside&bit(j))pos.push_back(j);
        table(ab,pos,id);
        const auto& lookup=by;
        uint64_t scanned=0,missed=0;U example=0;
        std::vector<U> misses;
        constexpr unsigned CH=1<<15;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:scanned,missed)
        for(int block=0;block<int((n+CH-1)/CH);block++){
            U start=U(block)*CH,end=std::min(n,start+CH);
            U held=unrank0(start,h);
            for(U i=start;i<end;i++,held=next0(held)){
                if((yes[old][i/8]>>(i%8))&1)continue;
                scanned++;
                U whole=s|convert(held,ab),r=0;bool covered=false;
                do{
                    auto f=lookup.find(r);
                    if(f!=lookup.end())for(const auto& z:f->second){
                        U moved=image(whole,inv[z.perm]),ts=templates[z.seed];
                        ok((moved&ts)==ts,"projective image misses its template");
                        U j=rk(compact(moved,FULL^ts));
                        ok(j<n,"projected rank range");
                        if((yes[z.seed][j/8]>>(j%8))&1){covered=true;break;}
                    }
                    if(covered)break;
                    r=(r-held)&held;
                }while(r);
                if(!covered){
                    missed++;
                    #pragma omp critical
                    {example=std::max(example,whole);if(argc>5)misses.push_back(whole);}
                }
            }
        }
        if(missed)complete=false;
        if(argc>5){
            std::sort(misses.begin(),misses.end());
            std::ostringstream name;name<<args[5]<<std::hex<<s<<"-"<<std::dec<<h<<".txt";
            std::ofstream file(name.str());
            for(U kept:misses)file<<std::hex<<kept<<"\n";
            ok(file.good(),"missed mask output");
        }
        std::cout<<"seed "<<std::hex<<s<<std::dec<<" starts "<<scanned<<" missing after transport "<<missed<<" example "<<std::hex<<example<<std::dec<<std::endl;
    }
    return complete?0:1;
}
''',
    "quarter_gap_orbits.cpp": r'''// Identify orbits of retained masks left by the downward quarter cover.
// Read any number of hex mask files on the command line. Print one deletion
// mask per orbit for the separate direct full-basis counter.
#define PALEY_PROJECTIVE_ACTION_ONLY
#include "canonical_ranks.cpp"
int main(int argc,char**argv){
    if(argc<3)return 2;
    const int width=std::stoi(argv[1]);
    ok(width>=23 && width<=29,"unexpected residual width");
    std::set<U> unclassified;
    for(int j=2;j<argc;j++){
        std::ifstream f(argv[j]);ok(f.good(),"residual input");
        U s=0;while(f>>std::hex>>s){
            ok(!(s&~FULL) && std::popcount(s)==44-width,"mask width");
            unclassified.insert(s);
        }
        ok(f.eof(),"invalid residual mask");
    }
    const auto G=group();const auto total=unclassified.size();
    unsigned groups=0;
    while(!unclassified.empty()){
        U first=*unclassified.begin();size_t old=unclassified.size();
        for(const auto&g:G)unclassified.erase(image(first,g));
        ok(unclassified.size()<old,"representative did not cover itself");
        std::cout<<std::hex<<(FULL^first)<<std::dec<<" "<<old-unclassified.size()<<"\n";
        ++groups;
    }
    std::cerr<<"distinct raw masks "<<total<<" represented by "<<groups<<" projective orbits\n";
}
''',
    "quarter_method_referee.cpp": r'''// Direct all-bases verifier for one specified erasure of width 28 through 31.
// C++20 standard library only. Row 0 and column 0 are infinity.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Words = std::vector<Mask>;
constexpr int N = 44;

void check(bool p, const char* note) {
    if (!p) throw std::runtime_error(note);
}

Words paley() {
    std::array<bool,43> square{};
    for (int t=1;t<43;++t) square[t*t%43]=true;
    Words cols(N);
    for (int j=0;j<N;++j) for (int i=1;i<N;++i)
        if (j==0 || (i!=j && !square[(i-j+43)%43])) cols[j] |= Mask{1}<<i;
    for (int i=0;i<N;++i) for (int j=0;j<i;++j)
        check(std::popcount(cols[i]^cols[j])==22,"Paley Gram");
    return cols;
}

std::uint32_t restrict_rows(Mask w,const std::vector<int>& pos) {
    std::uint32_t v=0;
    for (int i=0;i<22;++i) v |= ((w>>pos[i])&1U)<<i;
    return v;
}

Mask expand_rows(std::uint32_t v,const std::vector<int>& pos) {
    Mask w=0;
    while (v) { const int i=std::countr_zero(v); w |= Mask{1}<<pos[i]; v &= v-1; }
    return w;
}

struct Record {
    Mask key;
    std::uint32_t word;
};

std::vector<Record> half(const Words& kept,const std::vector<int>& pos,bool right) {
    std::vector<std::uint32_t> equations;
    for (std::size_t i=2;i<kept.size();++i) equations.push_back(restrict_rows(kept[i],pos));
    // At most 14 digits in base 23; 23^14 is below 2^64.
    check(equations.size()<=14,"packing width");
    std::vector<Record> rows;
    for (std::uint32_t v=0;v<(1U<<22);v+=right?1:2) {
        if (std::popcount(v)!=11) continue;
        Mask key=0;
        for (auto eq:equations) {
            const auto dist=std::popcount(eq^v);
            key=23*key+(right ? 22-dist : dist);
        }
        rows.push_back({key,v});
    }
    check(rows.size()==(right ? 705432U : 352716U),"balanced half completeness");
    std::sort(rows.begin(),rows.end(),[](auto a,auto b){return a.key<b.key;});
    return rows;
}

Words candidates(const Words& cols,Mask deletion) {
    Words kept;
    for (int j=0;j<N;++j) if (!(deletion & (Mask{1}<<j))) kept.push_back(cols[j]);
    Mask gauge=kept.front();
    for (Mask& w:kept) w^=gauge;
    std::vector<int> sides[2];
    for (int r=0;r<N;++r) sides[(kept[1]>>r)&1U].push_back(r);
    check(sides[0].size()==22 && sides[1].size()==22 && sides[0][0]==0,"side partition");
    auto left=half(kept,sides[0],false), right=half(kept,sides[1],true);
    Words result;
    std::size_t i=0,j=0;
    while(i<left.size() && j<right.size()) {
        if(left[i].key<right[j].key) {++i;continue;}
        if(left[i].key>right[j].key) {++j;continue;}
        const Mask key=left[i].key;
        std::size_t ii=i+1,jj=j+1;
        while(ii<left.size() && left[ii].key==key) ++ii;
        while(jj<right.size() && right[jj].key==key) ++jj;
        for(auto a=i;a<ii;++a) for(auto b=j;b<jj;++b) {
            Mask w=expand_rows(left[a].word,sides[0])|expand_rows(right[b].word,sides[1]);
            for(Mask x:kept) check(std::popcount(w^x)==22,"wrong inner product");
            result.push_back(w^gauge);
        }
        i=ii;j=jj;
    }
    std::sort(result.begin(),result.end());
    check(std::adjacent_find(result.begin(),result.end())==result.end(),"duplicate sign line");
    for(int j0=0;j0<N;++j0)
        check(std::binary_search(result.begin(),result.end(),cols[j0])==bool((deletion>>j0)&1U),
              "old line membership");
    return result;
}

// Independent exact completion count. At every pivot partition maximal
// cliques using Bron--Kerbosch. Any clique of dimension |D| is maximal.
using Bits=std::vector<Mask>;
int card(const Bits& x) {int n=0;for(auto w:x)n+=std::popcount(w);return n;}
void drop(Bits& x,int i) {x[i/64]&=~(Mask{1}<<(i%64));}
void add(Bits& x,int i) {x[i/64]|=Mask{1}<<(i%64);}
Bits meet(const Bits& x,const Bits& y) {
    auto z=x; for(std::size_t i=0;i<x.size();++i) z[i]&=y[i]; return z;
}
int first(const Bits& x) {
    for(std::size_t i=0;i<x.size();++i) if(x[i]) return int(64*i)+std::countr_zero(x[i]);
    return -1;
}

struct Bases {
    const Words& words;
    const int width;
    const bool list;
    std::vector<Bits> adj;
    std::uint64_t found=0;
    std::vector<int> chosen;
    Bases(const Words& values,int d,bool verbose):words(values),width(d),list(verbose),
        adj(words.size(),Bits((words.size()+63)/64)) {
        for(int i=0;i<int(words.size());++i) for(int j=0;j<i;++j)
            if(std::popcount(words[i]^words[j])==22){add(adj[i],j);add(adj[j],i);}
    }
    void visit(Bits p,Bits x) {
        int need=width-int(chosen.size());
        if(!need) {
            check(!card(x) && !card(p),"clique exceeds erased-space dimension");
            ++found;
            if(list) {
                std::cout<<"basis";
                for(int j:chosen) std::cout<<" "<<std::hex<<words[j];
                std::cout<<std::dec<<"\n";
            }
            return;
        }
        if(card(p)<need) return;
        Bits px=p;
        for(std::size_t a=0;a<x.size();++a) px[a]|=x[a];
        int best=-1, largest=-1;
        for(std::size_t a=0;a<px.size();++a) {
            Mask w=px[a];
            while(w) {
                const int i=int(64*a)+std::countr_zero(w);
                int neighbors=0;
                for(std::size_t t=0;t<p.size();++t) neighbors+=std::popcount(p[t]&adj[i][t]);
                if(neighbors>largest){largest=neighbors;best=i;}
                w&=w-1;
            }
        }
        Bits branch=p;
        for(std::size_t a=0;a<p.size();++a) branch[a]&=~adj[best][a];
        for(int i=first(branch);i>=0;i=first(branch)) {
            chosen.push_back(i);
            visit(meet(p,adj[i]),meet(x,adj[i]));
            chosen.pop_back();
            drop(p,i);add(x,i);drop(branch,i);
            if(card(p)<need) return;
        }
    }
    void run() {
        Bits p((words.size()+63)/64);
        for(int i=0;i<int(words.size());++i) add(p,i);
        visit(p,Bits(p.size()));
    }
};

int main(int argc,char** argv) {
    try {
        bool list=false;
        if(argc==1) throw std::runtime_error("provide one or more hexadecimal erasure masks");
        const auto cols=paley();
        for(int i=1;i<argc;++i) {
            const std::string arg=argv[i];
            if(arg=="--list"){list=true;continue;}
            std::size_t consumed=0;
            Mask d=std::stoull(arg,&consumed,16);const int width=std::popcount(d);
            check(consumed==arg.size() && d<(Mask{1}<<N) && width>=28 && width<=31,"invalid deletion");
            const Words words=candidates(cols,d);
            Bases b(words,width,list); b.run();
            std::cout<<std::hex<<d<<std::dec<<" width "<<width<<" candidates "<<words.size()
                     <<" bases "<<b.found<<std::endl;
        }
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
''',
    "upper_fiber.cpp": r'''// Exhaustively enumerate every completion of the thirteen retained witness columns.
// The first sign-quarter must contribute eleven columns. Extend each such clique
// by all twenty-element cliques among its common neighbors outside this quarter.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <mutex>
#include "quarter_exact.cpp"
#define main referee_main
#include "quarter_method_referee.cpp"
#undef main

template<class Report> struct Enumerate {
    const CliqueSearch& g;
    const Words& lines;
    Report callback;
    using Set=std::vector<Word>;
    void visit(Set pool,int need,Words& chosen) const {
        if(!need){callback(chosen);return;}
        std::vector<int> order,bound;
        color(pool,order,bound);
        Set child(g.pitch);
        for(int p=int(order.size())-1;p>=0;p--){
            if(bound[p]<need)return;
            int v=order[p];
            int n=0;
            for(int w=0;w<g.pitch;w++){child[w]=pool[w]&g.graph[v*g.pitch+w];n+=std::popcount(child[w]);}
            if(n>=need-1){
                chosen.push_back(lines[v]);
                visit(child,need-1,chosen);
                chosen.pop_back();
            }
            pool[v/64]&=~(Word(1)<<(v%64));
        }
    }
    void color(const Set& pool,std::vector<int>& order,std::vector<int>& bound) const {
        int count=0;for(auto w:pool)count+=std::popcount(w);
        order.reserve(count);bound.reserve(count);Set rest=pool,bag(g.pitch);
        for(int c=1;int(order.size())<count;++c){
            bag=rest;
            for(int j=0;j<g.pitch;j++)while(bag[j]){
                int b=std::countr_zero(bag[j]),v=64*j+b;auto bit=Word(1)<<b;
                bag[j]^=bit;rest[j]^=bit;order.push_back(v);bound.push_back(c);
                for(int u=j;u<g.pitch;u++)bag[u]&=~g.graph[v*g.pitch+u];
            }
        }
    }
    Set full()const{Set a(g.pitch,~Word(0));if(g.n%64)a.back()=(Word(1)<<(g.n%64))-1;return a;}
    void parallel(int need)const{
        auto pool=full();std::vector<int> order,bound;
        color(pool,order,bound);std::vector<Set> sub(order.size());int last=int(order.size());
        while(last>0&&bound[last-1]>=need){
            int v=order[--last];Set p(g.pitch);
            for(int w=0;w<g.pitch;w++)p[w]=pool[w]&g.graph[v*g.pitch+w];
            sub[last]=std::move(p);pool[v/64]&=~(Word(1)<<(v%64));
        }
        #pragma omp parallel for schedule(dynamic,1)
        for(int p=last;p<int(order.size());p++){Words trail{lines[order[p]]};visit(sub[p],need-1,trail);}
    }
};
int main(){
    auto old=paley();Word d=(Word(1)<<44)-1;
    for(int i:{0,1,2,3,8,10,11,18,23,33,38,39,40})d^=Word(1)<<i;
    auto lines=candidates(old,d);Words group,others;std::atomic<uint64_t> qcount=0,total=0,extend=0;
    auto which=[](Word w){int x=(w>>11)&1;return (x^((w>>26)&1))*2+(x^((w>>32)&1));};
    int demand=0;for(int j=0;j<44;j++)if(d&(Word(1)<<j))demand+=which(old[j])==3;
    for(auto w:lines)(which(w)==3?group:others).push_back(w);
    check(demand==11 && lines.size()==13765,"inputs");
    std::cout<<"all sign lines "<<lines.size()<<" selected quarter "<<group.size()<<" demand "<<demand<<std::endl;
    CliqueSearch part(group.data(),int(group.size())); std::mutex lock;
    auto finish=[&](const Words& first){
        qcount++;Words tail;
        for(auto v:others)if(std::all_of(first.begin(),first.end(),[=](Word w){return std::popcount(w^v)==22;}))tail.push_back(v);
        if(tail.size()<20)return;
        extend++;CliqueSearch remaining(tail.data(),int(tail.size()));
        auto solution=[&](const Words& last){
            Words all=first;all.insert(all.end(),last.begin(),last.end());std::sort(all.begin(),all.end());
            std::scoped_lock guard(lock);std::cout<<"basis "<<++total;
            for(auto w:all)std::cout<<" "<<std::hex<<w<<std::dec;std::cout<<std::endl;
        };
        Enumerate next{remaining,tail,solution}; Words stack;next.visit(next.full(),20,stack);
    };
    Enumerate run{part,group,finish};run.parallel(demand);
    check(qcount==2 && extend==2 && total==2,"unexpected witness fiber");
    std::cout<<"quarter cliques "<<qcount<<" eligible residuals "<<extend<<" total bases "<<total<<std::endl;
}
''',
    "check_cover.py": r'''"""Independent finite design check for covering every Paley-44 deletion of size 21."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def matrix():
    q=43
    sq={i*i % q for i in range(1,q)}
    return [[1 if i==0 or (j!=0 and (i==j or (i-j)%q in sq)) else -1
             for j in range(q+1)] for i in range(q+1)]


def main():
    h=matrix()
    n=len(h)
    require(all(sum(x*y for x,y in zip(a,b))==0 for a,b in combinations(h,2)),"Hadamard")
    inv=(1,0)+tuple(1+(-pow(x,-1,43))%43 for x in range(1,43))
    tr=(0,)+tuple(1+(x+1)%43 for x in range(43))
    step=tuple(inv[tr[tr[tr[tr[i]]]]] for i in range(n))
    for perm in (tr,inv,step):
        require(sorted(perm)==list(range(n)),"permutation")
        signs=[[h[perm[i]][perm[j]]*h[i][j] for j in range(n)] for i in range(n)]
        require(all(signs[i][j]*signs[0][0]==signs[i][0]*signs[0][j]
                    for i in range(n) for j in range(n)), "signed equivalence")
    ordered=[0]
    while step[ordered[-1]]!=0:
        require(step[ordered[-1]] not in ordered,"improper cycle")
        ordered.append(step[ordered[-1]])
    require(ordered==[0,1,33,38,23,39,2,18,3,8,40],"template indexing")
    initial=tuple(sorted(ordered))
    blocks={initial}
    todo=deque([initial])
    while todo:
        b=todo.popleft()
        for perm in (tr,inv):
            img=tuple(sorted(perm[i] for i in b))
            if img not in blocks:
                blocks.add(img)
                todo.append(img)
    incidences=[]
    for j in (1,2,3):
        counts=Counter(c for b in blocks for c in combinations(b,j))
        require(len(counts)==comb(n,j) and min(counts.values())==max(counts.values()),
                "the orbit is not a three-design")
        incidences.append(next(iter(counts.values())))
    d=21
    # Falling-factorial moments E[X(X-1)...], valid for every fixed erased d-set.
    h1,h2,h3=[Fraction(comb(d,j)*lam,len(blocks)) for j,lam in zip((1,2,3),incidences)]
    mean=6*h3+6*h2+h1 - 18*(2*h2+h1) + 105*h1-196
    require(mean==Fraction(-37,43),"cubic moment")
    triples=set(combinations(range(len(ordered)),3))
    reps=set()
    for t in triples:
        reps.add(min(tuple(sorted((i+s)%11 for i in t)) for s in range(11)))
    require(len(reps)==15,"number of retained templates")
    print(f"{len(blocks)} distinct 11-sets, incidence multiplicities {incidences}")
    print(f"21 erased, cubic moment {mean}, {len(reps)} eight-column templates")
    return ordered,sorted(reps)


if __name__=="__main__":
    main()
''',
    "quarter_pattern_masks.py": r'''"""Generate the 64 selected old Paley column masks without optional libraries."""
from itertools import combinations
from random import Random
import sys


def compact_quarters(seed):
    if seed.bit_count()!=7 or not 0<=seed<1<<44:raise ValueError("seven-label template")
    full=(1<<44)-1
    residues={x*x%43 for x in range(1,43)}
    rows=[sum(1<<j for j in range(44) if i and (not j or (i!=j and (i-j)%43 not in residues)))
          for i in range(44)]
    quarters=set()
    for a,b,c in combinations(rows,3):
        ab,ac=a^b,a^c
        for u in (ab,full^ab):
            for v in (ac,full^ac):
                q=u&v
                if q.bit_count()!=11:raise ValueError("Paley sign class size")
                if not q&seed:quarters.add(q)
    chosen=Random(44).sample(sorted(quarters),64)
    outside=[j for j in range(44) if not seed>>j&1]
    return [sum(((q>>j)&1)<<i for i,j in enumerate(outside)) for q in chosen]


if __name__=="__main__":
    print(" ".join(format(q,"x") for q in compact_quarters(int(sys.argv[1],16))))
''',
    "quarter_supplement.py": r'''"""Verify all fixed-label completions on residual projective representatives."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
import re
import subprocess


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counter",type=Path,help="compiled quarter_method_referee.cpp")
    parser.add_argument("orbit_list",type=Path,nargs="+")
    parser.add_argument("--jobs",type=int,default=1)
    args=parser.parse_args()
    full=(1<<44)-1
    rows=[sum(1<<j for j in range(44) if i and (j==0 or (i!=j and pow((i-j)%43,21,43)==42)))
          for i in range(44)]
    halves={a^b^g for a,b in combinations(rows,2) for g in (0,full)}
    if len(halves)!=1892:raise ValueError("row-pair halves")
    representatives={}
    for path in args.orbit_list:
        for line in path.read_text(encoding="ascii").splitlines():
            deletion,multiplicity=line.split()
            d=int(deletion,16)
            if d in representatives or not 23<=d.bit_count()<=29 or int(multiplicity)<1:
                raise ValueError("invalid orbit record")
            representatives[d]=int(multiplicity)
    keys=sorted(representatives)
    if not keys:raise ValueError("empty supplement")
    # For widths below the independent counter's minimum, extend by literal
    # columns without completing another row half. Every basis before extension
    # gives a distinct basis after extension by appending the extra old columns.
    def padded(d):
        contained={h for h in halves if not h&~d}
        for j in range(44):
            if d.bit_count()>=28:break
            enlarged=d|1<<j
            if all(h&~enlarged for h in halves-contained):d=enlarged
        if d.bit_count()<28:raise ValueError("no checked padding")
        return d
    def check(batch):
        padded_batch=[padded(d) for d in batch]
        process=subprocess.run([str(args.counter.resolve()),*(f"{d:x}" for d in padded_batch)],
                               capture_output=True,text=True,check=True)
        lines=process.stdout.splitlines()
        if len(lines)!=len(batch):raise ValueError("incomplete counter output")
        answer=[]
        for d,large,line in zip(batch,padded_batch,lines):
            m=re.fullmatch(r"([0-9a-f]+) width ([0-9]+) candidates ([0-9]+) bases ([0-9]+)",line)
            if not m or int(m[1],16)!=large or int(m[2])!=large.bit_count():raise ValueError(line)
            expected=1+sum(not h&~d for h in halves)
            if expected not in (1,2) or int(m[3])<d.bit_count() or int(m[4])!=expected:raise ValueError(line)
            answer.append((d.bit_count(),int(m[3]),expected))
        return answer
    counts=Counter()
    ranges={}
    batches=[keys[i:i+8] for i in range(0,len(keys),8)]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for batch in pool.map(check,batches):
            for width,candidates,bases in batch:
                counts[width,bases]+=1
                lo,hi=ranges.get(width,(candidates,candidates))
                ranges[width]=min(lo,candidates),max(hi,candidates)
    for width,(lo,hi) in sorted(ranges.items()):
        masks=sum(n for d,n in representatives.items() if d.bit_count()==width)
        print(f"width {width} has {masks} raw masks, {counts[width,1]} one-basis and "
              f"{counts[width,2]} two-basis representatives, {lo}..{hi} candidate lines",flush=True)


if __name__=="__main__":
    main()
''',
    "controls.py": r'''"""Verify the ordinary upper witness and every width-30 erasure containing two row halves.

The default controls need only Python. Pass --all-two-half-bases for the
unrestricted sign join and clique enumeration on this subclass (NumPy >= 2).
"""
import argparse
from collections import Counter
from itertools import combinations
from math import comb

# A set bit means a minus sign. Bit zero is the infinity row. All columns have
# first sign +1, so equality of masks is equality of projective sign lines.
ALTERNATE = """
ffffffffffe 94ef8b82358 35929df1704 b253be2e08c e08d64a77c4 64a77c5c11a
29df17046b2 17046b253be 53be2e08d64 77c5c11ac94 c94ef8b8234 be2e08d64a6
48830befc3c 364a72cde50 98641d3ddd0 7c4a552296e 2ec5aeb1862 434b8874fca
8223d613f36 ad23e3685e0 dbe2e58540a e7291d89aa8 e3504fd6170 9d917816e68
5c71a4c4bb4 317920bb53a 46bab1370f0 7839cb1d246 2a3ced62e18 df17046b252
84d8cc494fe aa922198bde 4ef05aaa782 1ba956f00dc 929dd1ec922 85e8277ea06
ce5d335150c f0f64271aa8 f988ba43992 017779c38c6 2be4904f36c 5004b7da6ea
e53492a4c5e 0d1ec69f988
"""
RETAINED = [0, 1, 2, 3, 8, 10, 11, 18, 23, 33, 38, 39, 40]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def paley_columns():
    """Evaluate the character by Euler's criterion in F_43."""
    points = [(1, 0)] + [(a, 1) for a in range(43)]
    result = []
    for j, (a, b) in enumerate(points):
        mask = 0
        for i, (c, d) in enumerate(points):
            if i != j and pow(c*b-d*a, 21, 43) == 42:
                mask |= 1 << i
        result.append(mask)
    return result


def profiles(columns):
    return Counter(abs(44 - 2*(a^b^c^d).bit_count())
                   for a,b,c,d in combinations(columns, 4))


def check_upper():
    paley = paley_columns()
    other = [int(s,16) for s in ALTERNATE.split()]
    for columns in (paley, other):
        require(len(columns) == 44 and all(0 <= c < 1 << 44 and c % 2 == 0 for c in columns), "sign masks")
        require(all((a^b).bit_count() == 22 for a,b in combinations(columns,2)), "Gram matrices")
    require([j for j,c in enumerate(paley) if c in other] == RETAINED, "retained columns")
    require(profiles(paley) == {4:102641,12:33110}, "Paley 4-profile")
    require(profiles(other) == {4:106186,12:27848,20:1680,28:37}, "second 4-profile")
    a,b,c,d = (other[j] for j in (0,2,38,40))
    require(abs(44-2*(a^b^c^d).bit_count()) == 28, "single quartet witness")
    print("13 fixed column lines in the original row order, 31 erased")
    print("one quartet has absolute sum 28; the Paley maximum is 12")
    print("both integer column Gram matrices equal 44 times the identity")


def restricted(word, indices):
    return sum(((word >> i) & 1) << j for j,i in enumerate(indices))


def balanced_records(columns, indices, signs, right):
    key = np.zeros(len(signs), dtype=np.uint64)
    for col in columns:
        distance = np.bitwise_count(signs ^ np.uint32(restricted(col, indices)))
        key = (key << 5) | (22 - distance if right else distance)
    lift = np.zeros(len(signs), dtype=np.uint64)
    for j,i in enumerate(indices):
        lift |= ((signs >> j) & 1).astype(np.uint64) << i
    return key, lift


def allowed_lines(h, keep, words):
    # The first retained column supplies the row signs. Orthogonality to the
    # first two columns forces weight eleven in each of the following halves.
    gauge = h[keep[0]]
    gauged = [h[j] ^ gauge for j in keep]
    equal = [i for i in range(44) if not ((gauged[1] >> i) & 1)]
    different = sorted(set(range(44)) - set(equal))
    require(equal[0] == 0 and len(equal) == len(different) == 22, "row partition")
    left_key, left_masks = balanced_records(gauged[2:], equal, words[words % 2 == 0], False)
    right_key, right_masks = balanced_records(gauged[2:], different, words, True)
    order = np.argsort(left_key)
    ordered = left_key[order]
    lower = np.searchsorted(ordered, right_key)
    upper = np.searchsorted(ordered, right_key, side="right")
    result = []
    for j in np.flatnonzero(lower < upper):
        result.extend(int(left_masks[order[i]] ^ right_masks[j]) ^ gauge
                      for i in range(lower[j],upper[j]))
    require(len(result) == len(set(result)), "duplicate sign line")
    require(all(all((y ^ h[t]).bit_count() == 22 for t in keep) for y in result),
            "bad join")
    return result


def orthogonal_bases(lines, size):
    masks = np.asarray(lines, dtype=np.uint64)
    neighbours = [int.from_bytes(np.packbits(np.bitwise_count(masks ^ y) == 22,
                                             bitorder="little").tobytes(),"little") for y in masks]
    def extend(pool, needed, chosen):
        if not needed:
            yield [lines[i] for i in chosen]
            return
        if pool.bit_count() < needed:
            return
        # Peel needed-1 independent color classes. Any clique of size needed
        # must contain a remaining point. Branch on its first remaining point.
        left = pool
        for _ in range(needed-1):
            available = left
            while available:
                bit = available & -available
                left ^= bit
                available = (available ^ bit) & ~neighbours[bit.bit_length()-1]
            if not left:
                return
        while left:
            bit = left & -left
            i = bit.bit_length()-1
            left ^= bit
            pool ^= bit
            yield from extend(pool & neighbours[i], needed-1, chosen+[i])
    yield from extend((1 << len(lines))-1, size, [])


FULL = (1 << 44) - 1


def all_double_halves(columns):
    rows = [sum(((c >> i) & 1) << j for j, c in enumerate(columns)) for i in range(44)]
    halves = {}
    for i, j in combinations(range(44), 2):
        for flip in (0, 1):
            # Swap i,j and optionally negate both. It moves exactly these columns.
            moved = rows[i] ^ rows[j] ^ (FULL if flip else 0)
            require(moved.bit_count() == 22 and moved not in halves, "distinct half")
            halves[moved] = (i, j, flip)
    pairs = {}
    for s, t in combinations(halves, 2):
        union = s | t
        require(union.bit_count() >= 30, "half-union lower bound")
        if union.bit_count() == 30:
            require(union not in pairs, "a union has more than one pair of halves")
            require(len(set(halves[s][:2] + halves[t][:2])) == 4, "disjoint row pairs")
            pairs[union] = (halves[s], halves[t])
    require(len(halves) == 1892 and len(pairs) == 198660, "double-half census")
    return pairs


def signed_projective_maps(columns):
    perms = [(0,) + tuple(1 + (i + 1) % 43 for i in range(43)),
             (1, 0) + tuple(1 + (-pow(i, -1, 43)) % 43 for i in range(1, 43))]
    transforms = []
    for p in perms:
        require(sorted(p) == list(range(44)), "projective generator")
        residual = [[((columns[j] >> i) ^ (columns[p[j]] >> p[i])) & 1
                     for j in range(44)] for i in range(44)]
        require(all((residual[i][j] ^ residual[0][0]) ==
                    (residual[i][0] ^ residual[0][j]) for i in range(44) for j in range(44)),
                "signed simultaneous row and column action")
        chunks = []
        for start in range(0, 44, 8):
            chunks.append([sum(1 << p[start+i] for i in range(min(8, 44-start)) if b >> i & 1)
                           for b in range(256)])
        transforms.append(chunks)
    return transforms


def orbit_representatives(pairs, maps):
    remaining = set(pairs)
    while remaining:
        seed = min(remaining)
        pending = [seed]
        remaining.remove(seed)
        size = 0
        while pending:
            mask = pending.pop()
            size += 1
            for chunks in maps:
                image = sum(t[(mask >> (8*j)) & 255] for j, t in enumerate(chunks))
                require(image in pairs, "projective image left the double-half family")
                if image in remaining:
                    remaining.remove(image)
                    pending.append(image)
        yield seed, size


def switched(columns, exchange):
    i, j, flip = exchange
    out = []
    for c in columns:
        if ((c >> i) ^ (c >> j) ^ flip) & 1:
            c ^= (1 << i) | (1 << j)
        out.append(c ^ FULL if c & 1 else c)
    return out


def check_double_halves(exhaustive):
    cols = paley_columns()
    pairs = all_double_halves(cols)
    maps = signed_projective_maps(cols)
    orbits = list(orbit_representatives(pairs, maps))
    require(sum(size for _, size in orbits) == len(pairs), "orbit partition")
    print(f"{len(pairs):,} width-30 deletions contain two row-exchange halves, "
          f"in {len(orbits)} projective orbits", flush=True)
    if exhaustive:
        global np
        import numpy as np
        words = np.arange(1 << 22, dtype=np.uint32)
        words = words[np.bitwise_count(words) == 11]
        require(len(words) == comb(22,11), "balanced words")
    for mask, size in orbits:
        a, b = pairs[mask]
        keep = [i for i in range(44) if not (mask >> i & 1)]
        survivors = {cols[i] for i in keep}
        known = {frozenset(g) for g in (cols, switched(cols,a), switched(cols,b),
                                         switched(switched(cols,a),b))}
        require(len(known) == 4 and all(survivors <= g for g in known), "four row exchanges")
        if exhaustive:
            lines = allowed_lines(cols, keep, words)
            found = {frozenset(basis) | survivors for basis in orthogonal_bases(lines, 30)}
            print(f"{mask:011x} deletions {size:,}, lines {len(lines)}, bases {len(found)}", flush=True)
            require(found == known, "other basis found on a two-half deletion")
    if exhaustive:
        print("each two-half deletion has exactly four bases, all signed row exchanges")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-two-half-bases", action="store_true")
    args = parser.parse_args()
    check_upper()
    check_double_halves(args.all_two_half_bases)


''',
    "burnside.py": r'''"""Count PSL(2,43) orbits on fourteen surviving columns using two generators."""
from collections import Counter
from math import comb


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def group_cycle_types():
    shift = bytes([0] + [1+(x+1)%43 for x in range(43)])
    inv = bytes([1,0] + [1+(-pow(x,-1,43))%43 for x in range(1,43)])
    # bytes.translate composes image tables on the left.
    tables = [bytes.maketrans(bytes(range(44)), g) for g in (shift, inv)]
    identity = bytes(range(44))
    seen, pending = {identity}, [identity]
    types = Counter()
    while pending:
        p = pending.pop()
        available = set(range(44))
        lengths = []
        while available:
            i = next(iter(available))
            j, length = i, 0
            while j in available:
                available.remove(j)
                length += 1
                j = p[j]
            require(i == j, "bad permutation cycle")
            lengths.append(length)
        types[tuple(sorted(lengths))] += 1
        for table in tables:
            image = p.translate(table)
            if image not in seen:
                seen.add(image)
                pending.append(image)
    require(len(seen) == 39732, "projective group order")
    return types


def invariant_subsets(cycles, k):
    """Use binomial choices in each group of equal-length cycles."""
    poly = [1] + [0]*k
    for length, count in Counter(cycles).items():
        poly = [sum(comb(count,j)*poly[i-j*length]
                    for j in range(min(i//length,count)+1)) for i in range(k+1)]
    return poly[k]


if __name__ == "__main__":
    cycle_types = group_cycle_types()
    fixed = sum(count*invariant_subsets(cycles,14) for cycles,count in cycle_types.items())
    orbits, rem = divmod(fixed, sum(cycle_types.values()))
    require(rem == 0 and orbits == 2897206, "Burnside count")
    print(f"{sum(cycle_types.values()):,} projective permutations, "
          f"{len(cycle_types)} cycle types, {fixed:,} fixed incidences")
    print(f"{orbits:,} projective orbits of fourteen retained columns")
''',
    "fixed_width22.py": r'''"""Exact Paley-44 erasure classification. Requires Python 3.10+ and a C++17 compiler."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def matrix():
    q=43
    sq={i*i % q for i in range(1,q)}
    return [[1 if i==0 or (j!=0 and (i==j or (i-j)%q in sq)) else -1
             for j in range(q+1)] for i in range(q+1)]


def verify_design():
    h=matrix()
    n=len(h)
    require(all(sum(x*y for x,y in zip(a,b))==0 for a,b in combinations(h,2)),"Hadamard")
    inv=(1,0)+tuple(1+(-pow(x,-1,43))%43 for x in range(1,43))
    tr=(0,)+tuple(1+(x+1)%43 for x in range(43))
    step=tuple(inv[tr[tr[tr[tr[i]]]]] for i in range(n))
    for perm in (tr,inv,step):
        require(sorted(perm)==list(range(n)),"permutation")
        signs=[[h[perm[i]][perm[j]]*h[i][j] for j in range(n)] for i in range(n)]
        require(all(signs[i][j]*signs[0][0]==signs[i][0]*signs[0][j]
                    for i in range(n) for j in range(n)), "signed equivalence")
    ordered=[0]
    while step[ordered[-1]]!=0:
        require(step[ordered[-1]] not in ordered,"improper cycle")
        ordered.append(step[ordered[-1]])
    require(ordered==[0,1,33,38,23,39,2,18,3,8,40],"template indexing")
    initial=tuple(sorted(ordered))
    blocks={initial}
    todo=deque([initial])
    while todo:
        b=todo.popleft()
        for perm in (tr,inv):
            img=tuple(sorted(perm[i] for i in b))
            if img not in blocks:
                blocks.add(img)
                todo.append(img)
    incidences=[]
    for j in (1,2,3):
        counts=Counter(c for b in blocks for c in combinations(b,j))
        require(len(counts)==comb(n,j) and min(counts.values())==max(counts.values()),
                "the orbit is not a three-design")
        incidences.append(next(iter(counts.values())))
    d=22
    # Falling-factorial moments E[X(X-1)...], valid for every fixed erased d-set.
    h1,h2,h3=[Fraction(comb(d,j)*lam,len(blocks)) for j,lam in zip((1,2,3),incidences)]
    mean=6*h3+6*h2+h1 - 24*(2*h2+h1) + 185*h1-450
    require(mean==Fraction(-342,43),"cubic moment")
    triples=set(combinations(range(len(ordered)),4))
    reps=set()
    for t in triples:
        reps.add(min(tuple(sorted((i+s)%11 for i in t)) for s in range(11)))
    require(len(reps)==30,"number of retained templates")
    print(f"{len(blocks)} distinct 11-sets, incidence multiplicities {incidences}")
    print(f"22 erased, cubic moment {mean}, {len(reps)} seven-column templates")
    return ordered,sorted(reps)




KERNEL = r''' + "'''" + r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
int weight(std::uint64_t word) { return static_cast<int>(__popcnt64(word)); }
#else
int weight(std::uint64_t word) { return __builtin_popcountll(word); }
#endif

using Mask = std::uint64_t;
constexpr int order = 44;
constexpr int half = 22;
constexpr int width = 22;
constexpr unsigned half_masks = 1U << half;
constexpr unsigned buckets = 1U << 21;
constexpr Mask all = (Mask(1) << order) - 1;
struct LeftHalf { Mask key; unsigned mask; };

// The hash locates a bucket only. Every match compares the full 35-bit key.
unsigned bucket(Mask key) {
    key ^= key >> 30;
    key *= UINT64_C(0xbf58476d1ce4e5b9);
    key ^= key >> 27;
    key *= UINT64_C(0x94d049bb133111eb);
    key ^= key >> 31;
    return static_cast<unsigned>(key) & (buckets - 1);
}

std::array<Mask, order> paley() {
    bool square[43] = {};
    for (int a = 1; a < 43; ++a) square[(a*a) % 43] = true;
    std::array<Mask, order> h{};
    for (int j = 0; j < order; ++j)
        for (int i = 1; i < order; ++i)
            if (j == 0 || (i != j && !square[(i-j+43) % 43]))
                h[j] |= Mask(1) << i;
    for (int j = 0; j < order; ++j)
        for (int i = 0; i < j; ++i)
            if (weight(h[i] ^ h[j]) != half) throw std::runtime_error("matrix");
    return h;
}

// Digits are distances in 0..22, so five bits per coordinate suffice.
Mask distance_key(unsigned mask, const std::array<unsigned, 7>& fixed, bool right) {
    Mask key = 0;
    for (unsigned word : fixed) {
        int distance = weight(mask ^ word);
        key = (key << 5) | static_cast<Mask>(right ? half-distance : distance);
    }
    return key;
}

// Within a shard, the high part of a compressed 37-bit support fits in 31 bits.
void extensions(std::vector<unsigned>& result, unsigned support, unsigned available, int need) {
    if (need == 0) {
        result.push_back(support);
        return;
    }
    while (available) {
        unsigned first = available & (0U-available);
        available ^= first;
        extensions(result, support | first, available, need-1);
    }
}

// Sort exact integer masks in three passes. No hashing is used for multiplicities.
void radix_sort(std::vector<unsigned>& masks, std::vector<unsigned>& temp) {
    temp.resize(masks.size());
    for (int shift : {0, 11, 22}) {
        std::array<size_t, 2048> offset{};
        for (auto value : masks) ++offset[(value >> shift) & 2047];
        size_t before = 0;
        for (auto& count : offset) {
            size_t end = before + count;
            count = before;
            before = end;
        }
        for (auto value : masks) temp[offset[(value >> shift) & 2047]++] = value;
        masks.swap(temp);
    }
}

int main(int argc, char** argv) {
    if (argc != 8) return 2;
    auto columns = paley();
    Mask eligible = all;
    std::array<unsigned, 7> left{}, right{};
    for (int i = 0; i < 7; ++i) {
        int j = std::atoi(argv[i+1]);
        if (j < 0 || j >= order || !(eligible & (Mask(1) << j))) return 2;
        eligible ^= Mask(1) << j;
        left[i] = columns[j] & (half_masks-1);
        right[i] = columns[j] >> half;
    }
    std::vector<int> tested;
    for (int j = 0; j < order; ++j)
        if (eligible & (Mask(1) << j)) tested.push_back(j);

    // Left half bit zero is always zero, choosing y[0]=+1 for each line.
    std::vector<Mask> keys(half_masks/2);
    std::vector<unsigned> offsets(buckets+1);
    for (unsigned m = 0; m < half_masks; m += 2) {
        keys[m/2] = distance_key(m, left, false);
        ++offsets[bucket(keys[m/2])+1];
    }
    for (unsigned i = 0; i < buckets; ++i) offsets[i+1] += offsets[i];
    auto next = offsets;
    std::vector<LeftHalf> rows(half_masks/2);
    for (unsigned m = 0; m < half_masks; m += 2) {
        Mask key = keys[m/2];
        rows[next[bucket(key)]++] = {key, m};
    }

    std::uint64_t joins = 0;
    std::array<std::uint64_t, width+1> histogram{};
    std::vector<Mask> supports;
    for (unsigned m = 0; m < half_masks; ++m) {
        Mask key = distance_key(m, right, true);
        auto b = bucket(key);
        for (unsigned i = offsets[b]; i < offsets[b+1]; ++i) {
            if (rows[i].key != key) continue;
            ++joins;
            Mask y = (Mask(m) << half) | rows[i].mask;
            Mask support = 0;
            int size = 0;
            for (size_t j = 0; j < tested.size(); ++j) {
                if (weight(y ^ columns[tested[j]]) == half) continue;
                if (++size > width) break;
                support |= Mask(1) << j;
            }
            if (size > width) continue;
            ++histogram[size];
            if (size < 2) continue;
            // Independent lower-bound failure is enough to abort this certificate.
            if (size < 18) throw std::runtime_error("unexpected sparse sign line");
            supports.push_back(support);
        }
    }

    if (histogram[0] != 0 || histogram[1] != 37) return 3;
    std::cout << joins;
    for (int i = 18; i <= width; ++i) std::cout << " " << histogram[i];
    std::cout << "\n";

    // Fix the first six of the 37 eligible-index bits. This keeps memory bounded.
    constexpr unsigned high_bits = (1U << 31) - 1;
    std::vector<unsigned> masks, temp;
    for (unsigned prefix = 0; prefix < 64; ++prefix) {
        masks.clear();
        for (Mask s : supports) {
            if ((unsigned(s) & 63U & ~prefix) != 0) continue;
            auto high = static_cast<unsigned>(s >> 6);
            int missing = width - weight(prefix) - weight(high);
            if (missing >= 0) extensions(masks, high, high_bits ^ high, missing);
        }
        radix_sort(masks, temp);
        for (size_t i = 0; i < masks.size();) {
            size_t j = i+1;
            while (j < masks.size() && masks[i] == masks[j]) ++j;
            if (j-i >= 18) {
                Mask compressed = (Mask(masks[i]) << 6) | prefix;
                Mask original = 0;
                for (size_t t = 0; t < tested.size(); ++t)
                    if ((compressed >> t) & 1) original |= Mask(1) << tested[t];
                std::cout << original << " " << j-i << "\n";
            }
            i = j;
        }
    }
}
''' + "'''" + r'''

def compiler_command(directory):
    import os
    from pathlib import Path
    import platform
    import shutil
    import subprocess
    import sys

    if sys.platform == "win32":
        if shutil.which("cl"):
            return ["cl", "/nologo", "/O2", "/EHsc", "/std:c++17",
                    "scan.cpp", "/Fescan.exe"]
        program_files = os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)")
        vswhere = Path(program_files, "Microsoft Visual Studio", "Installer", "vswhere.exe")
        if vswhere.exists():
            install = subprocess.check_output([
                str(vswhere), "-latest", "-products", "*", "-requires",
                "Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
                "-property", "installationPath"], text=True).strip()
            if install:
                setup = Path(install, "VC", "Auxiliary", "Build", "vcvars64.bat")
                if setup.is_file():
                    (directory / "compile.cmd").write_text(
                        f'@call "{setup}" >nul\n@if errorlevel 1 exit /b 1\n'
                        '@cl /nologo /O2 /EHsc /std:c++17 scan.cpp /Fescan.exe\n')
                    return ["cmd.exe", "/d", "/c", "compile.cmd"]
    cxx = os.environ.get("CXX") or shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cxx:
        raise RuntimeError("Install a C++17 compiler (GCC, Clang, or x64 MSVC).")
    # Native instruction selection is safe because the binary runs on this machine.
    flags = ["-march=native"] if platform.machine().lower() in {"amd64", "x86_64"} else []
    return [cxx, "-std=c++17", "-O3", *flags, "scan.cpp",
            "-o", "scan.exe" if sys.platform == "win32" else "scan"]



def row_pair_bases():
    h = matrix()
    columns = [sum((h[i][j] < 0) << i for i in range(44)) for j in range(44)]
    full = (1 << 44)-1
    declarations = set()
    for i, j in combinations(range(44), 2):
        opposite = sum((h[i][c] != h[j][c]) << c for c in range(44))
        flip = (1 << i) | (1 << j)
        for erased in (opposite, opposite ^ full):
            require(erased.bit_count() == 22 and erased not in declarations, "row-pair halves")
            declarations.add(erased)
            old = [col for t, col in enumerate(columns) if (erased >> t) & 1]
            switched = [col ^ flip for col in old]
            # Each changed line crosses both toggled positions and all surviving columns stay fixed.
            actual = [col ^ flip if (erased >> t) & 1 else col for t, col in enumerate(columns)]
            require(all((c ^ d).bit_count() == 22 for c,d in combinations(actual,2)),
                    "switched columns not an orthogonal basis")
            require(all((c ^ d).bit_count() not in (0,22,44) for c in old for d in switched),
                    "old and switched columns can mix")
    require(len(declarations) == 1892, "row-exchange deletion count")
    return declarations


def main():
    from concurrent.futures import ThreadPoolExecutor
    from pathlib import Path
    import subprocess
    import sys
    from tempfile import TemporaryDirectory

    block, quadruples = verify_design()
    trades = row_pair_bases()
    with TemporaryDirectory(prefix="paley44-") as work:
        directory = Path(work)
        (directory / "scan.cpp").write_text(KERNEL, encoding="ascii")
        subprocess.run(compiler_command(directory), cwd=directory, check=True,
                       stdout=subprocess.PIPE)
        program = directory / ("scan.exe" if sys.platform == "win32" else "scan")

        def check_template(quad):
            fixed = [j for i,j in enumerate(block) if i not in quad]
            rows = subprocess.check_output([str(program), *map(str,fixed)], text=True).splitlines()
            joins, *hist = map(int, rows[0].split())
            require(len(hist) == 5 and hist[0] > 0 and joins > sum(hist), "scan transcript")
            survivors = {}
            for row in rows[1:]:
                mask, count = map(int,row.split())
                require(mask not in survivors, "duplicate deletion")
                survivors[mask] = count
            fixed_mask = sum(1 << j for j in fixed)
            expected = {m:22 for m in trades if (m & fixed_mask) == 0}
            require(survivors == expected, f"unexpected candidate deletions for {quad}")
            return len(expected)

        with ThreadPoolExecutor(2) as pool:
            appearances = sum(pool.map(check_template, quadruples))
    require(appearances == 235, "number of exception-template incidences")
    print("minimum support of an extra line: 18")
    print(f"{appearances} template appearances of row-pair deletions, 22 extra lines in each")
    print("every deletion of 21 columns has one restoration")
    print(f"exactly {len(trades):,} deletions of 22 columns have two restorations; all others have one")


if __name__ == "__main__":
    main()
''',
}


if __name__=="__main__":
    main()
