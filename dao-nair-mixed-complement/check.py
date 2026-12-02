"""Enumerate mixed squarefree degree patterns and compute regularity over F_2."""
from functools import cache
from itertools import combinations


def layers(n):
    return [[m for m in range(1<<n) if m.bit_count()==k] for k in range(n+1)]


def facets(mask):
    bits = mask
    while bits:
        bit = bits & -bits
        yield mask ^ bit
        bits ^= bit


def rank(columns):
    pivots = {}
    for vector in columns:
        while vector:
            lead = vector.bit_length()-1
            if lead not in pivots:
                pivots[lead] = vector
                break
            vector ^= pivots[lead]
    return len(pivots)


@cache
def nonlinear(n,k,gens):
    # Quotient regularity >= k witnesses ideal regularity greater than k.
    if not gens:
        return False
    faces = [w for w in range(1<<n) if not any(w&g==g for g in gens)]
    for w in range(1<<n):
        if w.bit_count()<=k:
            continue
        level = [[] for _ in range(n+2)]
        for f in faces:
            if f&w==f:
                level[f.bit_count()].append(f)
        next_rank = 0
        for j in range(n,k-1,-1):
            if not level[j]:
                continue
            rows = {f:1<<i for i,f in enumerate(level[j-1])}
            r = rank(sum(rows[g] for g in facets(f)) for f in level[j])
            if r+next_rank < len(level[j]):
                return True
            next_rank = r
    return False


def check_mixed(n,d,threshold):
    # Fix one minimal higher-degree generator T by permutation of coordinates.
    # Enough for the first-failure search here; the analytic proof handles
    # arbitrary generator degrees and all choices of the remaining generators.
    T = (1<<(d+1))-1
    layer = layers(n)
    required = set(facets(T))
    optional = sorted(set(layer[d])-required)
    counts, failures = {}, {}
    for m in range(d+1,threshold+2):
        found,failed = 0,0
        for extra in combinations(optional,m-len(required)):
            missing = required.union(extra)
            low = frozenset(set(layer[d])-missing)
            support = T
            for g in low:
                support |= g
            if not low or support!=(1<<n)-1:
                continue
            found += 1
            # Herzog–Hibi: test the uniform squarefree pieces individually.
            gens = low|{T}
            nonlin = any(nonlinear(n,k,frozenset(w for w in layer[k]
                         if any(w&g==g for g in gens))) for k in range(d,n+1))
            failed += nonlin
        counts[m],failures[m] = found,failed
        if m<=threshold and failed:
            raise ArithmeticError((d,n,m,failed))
    print(f"degree {d} on {n} variables, fixed higher generator: "
          f"{sum(counts[m] for m in counts if m<=threshold)} threshold cases pass; "
          f"{failures[threshold+1]} failures among {counts[threshold+1]} one step above.")
    return failures[threshold+1]


def sharp(d):
    n=d+2
    T=(1<<(d+1))-1
    U=(1<<(d-1))-1
    b,c,v=1<<(d-1),1<<d,1<<(d+1)
    missing=set(facets(T))|{v|tip|f for tip in (b,c) for f in facets(U)}
    low=frozenset(set(layers(n)[d])-missing)
    if len(missing)!=3*d-1 or not nonlinear(n,d,low):
        raise ArithmeticError(("sharp witness",d))
    print(f"degree {d}: {len(missing)} missing, {len(low)} low generators, nonlinear first piece.")


def linear_variable_cases(n):
    layer=layers(n)
    stock=[g for k in range(2,n+1) for g in layer[k]]
    all_levels=layers(n+1)
    linear=1<<n
    failed=0
    for selection in range(1,1<<len(stock)):
        residual=[g for i,g in enumerate(stock) if selection & (1<<i)]
        support=0
        for g in residual:
            support |= g
        if support!=linear-1 or any(a&b==a or a&b==b for a,b in combinations(residual,2)):
            continue
        gen=[linear,*residual]
        failed+=any(nonlinear(n+1,k,frozenset(w for w in all_levels[k]
                    if any(w&g==g for g in gen))) for k in range(1,n+2))
    if failed!=(3 if n==4 else 0):
        raise ArithmeticError(("degree-one threshold",n,failed))
    print(f"one linear generator and {n} missing variables: {failed} nonlinear ideals.")


def main():
    if not nonlinear(4,2,frozenset({3,12})) or nonlinear(3,2,frozenset({3,6})):
        raise ArithmeticError("induced matching")
    for n in range(2,5):
        linear_variable_cases(n)
    for n,d,cut in [(5,2,5),(5,3,7),(6,3,7),(6,4,10)]:
        if not check_mixed(n,d,cut):
            raise ArithmeticError("expected boundary failure")
    for d in range(3,7):
        sharp(d)


if __name__ == "__main__":
    main()
