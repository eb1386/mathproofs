"""Six-coordinate Hermitian completion census. Python 3.10+ and a C++20 compiler.
The full C++ source is included below. No external data or Python packages.
"""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile


def compiler():
    env = os.environ.copy()
    if os.name == 'nt' and not shutil.which('cl'):
        finder = Path(os.environ.get('ProgramFiles(x86)', '')) / 'Microsoft Visual Studio/Installer/vswhere.exe'
        if finder.exists():
            location = subprocess.check_output([finder, '-latest', '-products', '*',
                '-requires', 'Microsoft.VisualStudio.Component.VC.Tools.x86.x64',
                '-property', 'installationPath'], text=True).strip()
            setup = Path(location) / 'VC/Auxiliary/Build/vcvars64.bat'
            if location and setup.is_file():
                raw = subprocess.check_output(f'"{env["COMSPEC"]}" /u /d /c call "{setup}" >nul && set')
                for line in raw.decode('utf-16le').splitlines():
                    if '=' in line and not line.startswith('='):
                        name, val = line.split('=', 1)
                        env[name.upper()] = val
    msvc = shutil.which('cl', path=env.get('PATH')) if os.name == 'nt' else None
    if msvc:
        return [msvc, '/nologo', '/std:c++20', '/O2', '/EHsc', 'census.cpp', '/Fe:census.exe'], env
    cxx = os.environ.get('CXX') or shutil.which('g++') or shutil.which('clang++')
    if not cxx:
        raise RuntimeError('A C++20 compiler is required.')
    return [cxx, '-std=c++20', '-O3', '-pthread', 'census.cpp', '-o', 'census'], env


def run(exe, e, threads):
    p = subprocess.run([exe, str(e), str(threads)], cwd=exe.parent,
                       text=True, stdout=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError(p.stdout[-2000:])
    lines = p.stdout.splitlines()
    assert lines[0] == 'forms killing two or more points including zero 1681472'
    assert lines[1] == ('seeds 53743987, orbits 15814, normalized 2331847, weights '
                        '341:1 682:8 1705:92 3410:15713')
    assert 'UNKNOWN' not in p.stdout
    match = re.fullmatch(rf'Gold {e}, start 0, done 15814/15814, mass 53743987, '
                         r'survivors (\d+)\.\.(\d+), lines (\d+), triples (\d+), '
                         r'incidences (\d+), elapsed \d+ s', lines[-1])
    assert match, lines[-1]
    lower, upper, nline, nthree, nfour = map(int, match.groups())
    per_seed = 16 if e == 3 else 1
    assert nfour == 53743987 * per_seed
    print(f'x^{e}, seeds = 53743987, orbits = 15814, completions per seed = {per_seed}')
    print(f'survivors = {lower}..{upper}, lines = {nline}, three-spaces = {nthree}')
    print(f'seed incidences = {nfour}, outside the known list = 0', flush=True)


def graphs():
    # The nonzero switches split into triples with the same v^(-3).
    # Recompute all pair distances directly using binary rank on the
    # ten graph rows for the linear map ell -> ell(v) Tr(v^(-3) x^9).
    power = [1]
    for _ in range(1022):
        x = power[-1] << 1
        power.append(x ^ (1033 if x & 1024 else 0))
    assert set(power) == set(range(1, 1024))
    tr = []
    for i in range(1023):
        t = 0
        for k in range(10):
            t ^= power[(i << k) % 1023]
        assert t in (0, 1)
        tr.append(t)
    rows = [[0]*10]
    for i, v in enumerate(power):
        mask = sum(tr[(j-3*i) % 1023] << j for j in range(10))
        assert mask
        rows.append([mask if (v >> j) & 1 else 0 for j in range(10)])
    degrees = [0]*1024
    distances = Counter()
    for i, j in combinations(range(1024), 2):
        nonzero = {x ^ y for x, y in zip(rows[i], rows[j])} - {0}
        assert nonzero
        if len(nonzero) == 1:
            degrees[i] += 1
            degrees[j] += 1
            distances[1] += 1
        else:
            a, b = list(nonzero)[:2]
            assert nonzero <= {a, b, a ^ b}
            distances[2] += 1
    assert degrees == [1023] + [3]*1023
    assert distances == {1:2046, 2:521730}
    group = 2 * prod(1024 - 4**i for i in range(5))
    stabilizer = 10*1023
    assert group == 151608360960 * stabilizer
    print('10 coordinates, keep at least 7 each step, start at x^3')
    print('reachable spaces = 1024, maximum distance between them = 2')
    print('distance-one pairs = 2046, distance-two pairs = 521730')
    print('reachable spaces from x^9 = 1')
    print(f'group order = {group}, stabilizer = {stabilizer}, copies per center = {group//stabilizer}')


def main():
    if not __debug__:
        raise RuntimeError('Run without -O. The checks require assertions.')
    threads = int(os.environ.get('GOLD_THREADS', min(8, os.cpu_count() or 1)))
    if not 1 <= threads <= 64:
        raise ValueError('GOLD_THREADS must be in 1..64')
    command, env = compiler()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory/'census.cpp').write_text(SOURCE, encoding='ascii')
        subprocess.run(command, cwd=directory, env=env, stdout=subprocess.PIPE, check=True)
        exe = directory / ('census.exe' if os.name == 'nt' else 'census')
        for e in (3, 9):
            run(exe, e, threads)
    graphs()


SOURCE = r"""
// Exact enumeration including the center and all smaller distances.
// C++20. Do not define NDEBUG. Argument 1 = exponent, 2 = threads,
// 3 = optional orbit limit (0 means all), 4 = optional initial orbit index.
#ifdef NDEBUG
#error use assertions
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <mutex>
#include <set>
#include <thread>
#include <vector>
using namespace std;
using u64 = uint64_t;
using u16 = uint16_t;
using Key = array<u16,15>;
struct Orbit { Key key; int weight; };
constexpr int Z = 32768, P = 341;
int expg[1023], logg[1024];
int parity(int a) { return popcount(unsigned(a)) & 1; }

void field() {
    int x = 1;
    for(int i=0; i<1023; ++i) {
        assert(x && (!i || x != 1));
        expg[i]=x; logg[x]=i;
        x*=2;
        if(x>=1024) x^=1033;
    }
    assert(x==1);
    for(int i=1;i<1024;++i) assert(expg[logg[i]]==i);
}

vector<Orbit> orbits() {
    set<Key> seen;
    vector<Orbit> out;
    long long weight=0;
    // RREF representatives of the quotient by a distinguished anchor,
    // using increasing most-significant pivots and zeros in all pivot columns.
    int total=0;
    for(int f : {1,2,4}) {
        int count=0;
        for(int a=1;a<1024;++a) if(!(a&f))
        for(int b=2*bit_floor((unsigned)a);b<1024;++b) if(!(b&(f|bit_floor((unsigned)a))))
        for(int c=2*bit_floor((unsigned)b);c<1024;++c)
        if(!(c&(f|bit_floor((unsigned)a)|bit_floor((unsigned)b)))) {
            ++count;
            Key k{};
            for(int i=1;i<=15;++i)
                k[i-1]=((i&1)?f:0)^((i&2)?a:0)^((i&4)?b:0)^((i&8)?c:0);
            sort(k.begin(),k.end());
            if(seen.contains(k)) continue;
            int anchors=0;
            for(int j=0;j<10;++j) for(int h:k) {
                int e=(logg[h]<<j)%1023;
                int d=1023-(e-e%3);
                Key q{};
                for(int i=0;i<15;++i) q[i]=expg[((logg[k[i]]<<j)+d)%1023];
                sort(q.begin(),q.end());
                if(seen.insert(q).second)
                    for(int v:q) anchors+=v==1 || v==2 || v==4;
            }
            assert(seen.contains(k) && anchors>0 && 341*anchors%15==0);
            int w=341*anchors/15;
            assert(3410%w==0);
            out.push_back({k,w});
            weight+=w;
            total+=anchors;
        }
        assert(count==788035);
    }
    assert(total==3*788035 && weight==53743987);
    map<int,int> freq;
    for(auto &o:out) ++freq[o.weight];
    printf("seeds %lld, orbits %zu, normalized %zu, weights",weight,out.size(),seen.size());
    for(auto [w,n]:freq) printf(" %d:%d",w,n);
    puts(""); fflush(stdout);
    return out;
}

// For given point p, the two forms with complementary coefficient z
// that kill p have Gold coefficients lift[z][p] and lift[z][p]^ker[p].
alignas(64) u16 lift[Z][P];
int ker[P];
alignas(64) u64 bad[Z][16];
void precompute(int power) {
    int f[1024]={}, h[1024]={}, sub[1024];
    fill_n(sub,1024,-1);
    for(int i=0;i<32;++i) {
        int t=0;
        for(int j=0;j<5;++j) if((i>>j)&1) t^=expg[33*j];
        assert(sub[t]==-1); sub[t]=i;
    }
    for(int i=0;i<1023;++i) {
        int x=expg[i], r=sub[expg[33*i%1023]];
        assert(r>=0);
        f[x]=expg[power*i%1023];
        h[x]=expg[(12-power)*i%1023] | (r<<10);
    }
    int independent[25]={}, rank=0;
    for(int p=0;p<P;++p) {
        int x=expg[p], eq[10]={}, rhs[10]={};
        for(int j=0;j<10;++j) {
            int y=1<<j;
            int s=f[x]^f[y]^f[x^y], t=h[x]^h[y]^h[x^y];
            int polar=s|(t<<10);
            while(polar) {
                int b=bit_width((unsigned)polar)-1;
                if(!independent[b]) {independent[b]=polar; ++rank; break;}
                polar^=independent[b];
            }
            while(s) {
                int k=bit_width((unsigned)s)-1;
                if(!eq[k]) {eq[k]=s; rhs[k]=t; break;}
                s^=eq[k]; t^=rhs[k];
            }
            assert(s || !t);
        }
        assert(count(eq,eq+10,0)==1);
        int freebit=1<<int(find(eq,eq+10,0)-eq);
        auto solve=[&](int z, int a){
            for(int i=0;i<10;++i) if(eq[i] && (parity(eq[i]&a)^parity(rhs[i]&z))) a|=1<<i;
            return a;
        };
        ker[p]=solve(0,freebit);
        for(int i=0;i<15;++i) {
            int v=solve(1<<i,0);
            for(int z=0;z<(1<<i);++z) lift[(1<<i)+z][p]=lift[z][p]^v;
        }
    }
    assert(rank==25 && set<int>(ker,ker+P).size()==P);
    long long forbidden=0;
    for(int z=0;z<Z;++z) {
        u64 touched[16]={};
        for(int p=0;p<P;++p) {
            int b=lift[z][p];
            for(int t : {b,b^ker[p]}) {
                u64 bit=u64(1)<<(t&63);
                bad[z][t>>6]|=touched[t>>6]&bit;
                touched[t>>6]|=bit;
            }
        }
        for(u64 m:bad[z]) forbidden+=popcount(m);
    }
    assert(bad[0][0]==1);
    for(int i=1;i<16;++i) assert(!bad[0][i]);
    printf("forms killing two or more points including zero %lld\n",forbidden); fflush(stdout);
}

int goldExponent, traceMask[1024];
mutex printlock;
struct Search {
    vector<int> index=vector<int>(Z*16,-1), good;
    vector<array<u64,6>> hits;
    vector<u64> projection, compatible, scratch;
    int basis[4], stride, points[16];
    unsigned found;
    long long lines=0, triples=0, spaces=0;
    unsigned char proj[1024];
    int pk[P], closed[P];
    void select(const Key &key) {
        good.clear(); hits.clear();
        int dim=0, pivot=0, b[4]={};
        for(int t:key) {
            int v=t;
            for(int k=dim-1;k>=0;--k)
                if(v&bit_floor(unsigned(b[k]))) v^=b[k];
            if(!v) continue;
            assert(dim<4 && v==t && !(t&pivot));
            b[dim++]=t; pivot|=bit_floor(unsigned(t));
        }
        assert(dim==4);
        for(int i=0;i<16;++i) {
            points[i]=0;
            for(int j=0;j<4;++j) if((i>>j)&1) points[i]^=b[j];
        }
        u64 masks[16][16]={};
        for(int t=0;t<1024;++t) {
            int q=0;
            for(int i=0;i<4;++i) q |= parity(b[i]&t)<<i;
            proj[t]=q; masks[q][t>>6]|=u64(1)<<(t&63);
        }
        int nc=0;
        for(int p=0;p<P;++p) {
            pk[p]=proj[ker[p]];
            if(!pk[p]) closed[nc++]=p;
        }
        for(int z=0;z<Z;++z) {
            unsigned ok=65535;
            for(int i=0;i<nc;++i) ok&=~(1u<<proj[lift[z][closed[i]]]);
            while(ok) {
                int q=countr_zero(ok); ok&=ok-1;
                u64 any=0;
                for(int i=0;i<16;++i) any |= masks[q][i]&bad[z][i];
                if(any) continue;
                int val=16*z+q;
                index[val]=(int)good.size();
                good.push_back(val);
                array<u64,6> killed{};
                for(int p=0;p<P;++p) {
                    int j=q^proj[lift[z][p]];
                    if(!j || j==pk[p]) {
                        assert(pk[p]); killed[p>>6]|=u64(1)<<(p&63);
                    }
                }
                hits.push_back(killed);
            }
        }
    }

    // A pair spans a usable line iff the third point survives and the
    // first two kill disjoint sets of uncovered points. By linearity if
    // two distinct points on this line kill p then the third does as well.
    void adjacency() {
        int n=int(good.size());
        stride=(n+63)/64;
        projection.assign(size_t(P)*stride,0);
        compatible.assign(size_t(n)*stride,0);
        scratch.assign(size_t(4)*stride,0);
        for(int i=0;i<n;++i)
            for(int k=0;k<6;++k)
                for(u64 m=hits[i][k];m;m&=m-1)
                    projection[(64*k+countr_zero(m))*stride+i/64]|=u64(1)<<(i&63);
        for(int i=0;i<n;++i) {
            u64 *row=compatible.data()+size_t(i)*stride;
            int start=i/64;
            fill(row+start,row+stride,~u64(0));
            row[start]&=(~u64(1))<<(i&63);
            if(n&63) row[stride-1]&=(u64(1)<<(n&63))-1;
            for(int k=0;k<6;++k)
                for(u64 m=hits[i][k];m;m&=m-1) {
                    auto q=projection.data()+(64*k+countr_zero(m))*stride;
                    for(int t=start;t<stride;++t) row[t]&=~q[t];
                }
            for(int t=start;t<stride;++t)
                for(u64 m=row[t];m;m&=m-1) {
                    int j=64*t+countr_zero(m);
                    int third=index[good[i]^good[j]];
                    if(third<0) row[t]^=m&-m;
                    else if(third>j) ++lines;
                }
        }
        // Above the diagonal is sufficient. A reduced next basis vector has
        // a strictly higher pivot than every vector already in the span.
    }
    void extend(int d, int *vectors, int pivot, const Key &key) {
        int n=int(good.size());
        u64 *candidates=scratch.data()+d*stride;
        int begin=d ? (index[basis[d-1]]/64) : 0;
        for(int block=begin;block<stride;++block) {
            u64 word=d ? candidates[block] : ~u64(0);
            for(;word;word&=word-1) {
                int i=64*block+countr_zero(word);
                if(i>=n) break;
                int v=good[i];
                if(v&pivot || (pivot && v<int(bit_floor((unsigned)pivot)*2))) continue;
                basis[d]=v;
                bool valid=true;
                // New affine coset must be entirely present and have
                // disjoint hits both internally and against the old span.
                array<u64,6> occupied{};
                if(d>=2) {
                    for(int k=1;k<(1<<d);++k)
                        for(int t=0;t<6;++t) occupied[t]|=hits[index[vectors[k]]][t];
                }
                for(int k=0;k<(1<<d);++k) {
                    int x=v^vectors[k], j=index[x];
                    if(j<0) {valid=false; break;}
                    vectors[(1<<d)+k]=x;
                    if(d>=2) {
                        u64 common=0;
                        for(int t=0;t<6;++t) {
                            common|=occupied[t]&hits[j][t];
                            occupied[t]|=hits[j][t];
                        }
                        if(common) {valid=false; break;}
                    }
                }
                if(!valid) continue;
                if(d==2) ++triples;
                if(d==3) {
                    ++spaces;
                    int matches=0;
                    for(int j=0;j<(goldExponent==3?16:1);++j) {
                        int term=traceMask[points[j]];
                        bool match=true;
                        for(int row:basis) {
                            int want=parity(j & row) ? term : 0;
                            if((row>>4)!=want) match=false;
                        }
                        if(match) {
                            ++matches; assert(!(found&(1u<<j))); found|=1u<<j;
                        }
                    }
                    if(!matches) {
                        lock_guard<mutex> lock(printlock);
                        printf("UNKNOWN annihilator");
                        for(int t:key) printf(" %d",t);
                        printf(" quotient");
                        for(int x:basis) printf(" %d",x);
                        puts(""); fflush(stdout);
                    }
                    assert(matches==1);
                    continue;
                }
                u64 *next=candidates+stride;
                for(int j=block;j<stride;++j)
                    next[j]=d ? candidates[j] : ~u64(0);
                for(int k=1<<d;k<2<<d;++k) {
                    auto row=compatible.data()+size_t(index[vectors[k]])*stride;
                    for(int j=block;j<stride;++j) next[j]&=row[j];
                }
                extend(d+1,vectors,pivot|int(bit_floor((unsigned)v)),key);
            }
        }
    }
    void run(const Key &key) {
        found=0; spaces=lines=triples=0;
        select(key);
        adjacency();
        int vectors[16]={};
        extend(0,vectors,0,key);
        assert(found==(goldExponent==3?65535u:1u));
        for(int x:good) index[x]=-1;
    }
};

int main(int argc,char **argv) {
    int exponent=argc>1?atoi(argv[1]):3, workers=argc>2?atoi(argv[2]):1;
    int limit=argc>3?atoi(argv[3]):0, start=argc>4?atoi(argv[4]):0;
    assert((exponent==3 || exponent==9) && workers>0 && limit>=0 && start>=0);
    field(); precompute(exponent);
    goldExponent=exponent;
    for(int i=0;i<1023;++i) {
        int v=expg[i];
        for(int j=0;j<10;++j) {
            int t=0;
            for(int k=0;k<10;++k) t^=expg[((j+3069-3*i)<<k)%1023];
            assert(t==0 || t==1);
            traceMask[v]|=t<<j;
        }
        assert(traceMask[v]!=0);
    }
    auto all=orbits();
    int stop=limit?min((int)all.size(),start+limit):int(all.size());
    assert(start<stop);
    auto t0=chrono::steady_clock::now();
    atomic<int> work{start};
    long long count=0, mass=0, total=0, nlines=0, ntriples=0, hi=0, lo=1LL<<30;
    vector<thread> pool;
    for(int w=0;w<workers;++w) pool.emplace_back([&]{
        Search s;
        for(;;) {
            int i=work++;
            if(i>=stop) break;
            s.run(all[i].key);
            lock_guard<mutex> lock(printlock);
            ++count; mass+=all[i].weight;
            total+=s.spaces*all[i].weight;
            nlines+=s.lines; ntriples+=s.triples;
            hi=max(hi,(long long)s.good.size());
            lo=min(lo,(long long)s.good.size());
            if(count<=5 || count%250==0 || count==stop-start) {
                auto secs=chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-t0).count();
                printf("Gold %d, start %d, done %lld/%d, mass %lld, survivors %lld..%lld, lines %lld, triples %lld, incidences %lld, elapsed %lld s\n",
                     exponent,start,count,stop-start,mass,lo,hi,nlines,ntriples,total,(long long)secs);
                fflush(stdout);
            }
        }
    });
    for(auto &t:pool) t.join();
    assert(count==stop-start);
    if(!start && stop==(int)all.size()) assert(mass==53743987);
    assert(total==mass*(exponent==3?16:1));
    return 0;
}
"""

if __name__ == "__main__":
    main()
