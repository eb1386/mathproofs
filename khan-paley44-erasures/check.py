"""Exact Paley-44 erasure classification. Requires Python 3.10+ and a C++17 compiler."""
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




KERNEL = r'''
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
'''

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
