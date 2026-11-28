"""Exact cyclic difference-set obstruction for (9215, 4607, 2303).

Run with Python 3. No third-party packages or input files are needed.
"""
from collections import defaultdict
from itertools import product
from math import gcd, isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def powers(base, modulus):
    values = [1]
    value = base % modulus
    while value != 1:
        require(value not in values, "nonunit in multiplicative orbit")
        values.append(value)
        value = value * base % modulus
    return values


def labels():
    """Construct a 5 by 97 table of indices into [19, left tuple, right tuple]."""
    table = [[None] * 97 for _ in range(5)]
    for row in table:
        row[0] = 0
    for side, z in enumerate((1, 5)):
        for a in range(5):
            i, j = a, z
            for _ in range(48):
                require(table[i][j] is None, "overlap of two orbits")
                table[i][j] = 1 + 5*side + a
                i, j = 2*i % 5, 2*j % 97
            require((i,j) == (a,z), "orbit period")
    require(all(None not in row for row in table), "incomplete orbit partition")
    return table


def lag_pairs(table, dx, dz):
    counts = defaultdict(int)
    for i in range(5):
        for j in range(97):
            a = table[i][j]
            b = table[(i+dx)%5][(j+dz)%97]
            counts[tuple(sorted((a,b)))] += 1
    return sorted((a,b,c) for (a,b),c in counts.items())


def correlation(values, pairs):
    return sum(values[a]*values[b]*weight for a,b,weight in pairs)


def shell():
    # Each coordinate is odd, nonzero modulo 3, and its square is at most 154.
    values = [x for x in range(-isqrt(154), isqrt(154)+1) if x % 2 and x % 3]
    by_origin_and_norm = defaultdict(list)
    for v in product(values, repeat=5):
        norm = sum(x*x for x in v)
        if sum(v) == -1 and norm <= 154:
            by_origin_and_norm[v[0],norm].append(v)
    for (a,norm),left in by_origin_and_norm.items():
        for x in left:
            for y in by_origin_and_norm.get((-2-a,154-norm), []):
                yield (19, *x, *y)


def main():
    v, k, lam = 9215, 4607, 2303
    n = k-lam
    require(v==5*19*97 and k*(k-1)==lam*(v-1), "difference-set parameters")
    require(n==2**8*3**2 and gcd(n,v)==gcd(k,v)==1 and n>lam, "multiplier hypotheses")
    require(pow(3,43,v)==2 and len(powers(2,v))==144, "common full multiplier")
    h=pow(2,48,v)
    require(h%5==h%97==1 and len(powers(h,19))==3, "nonzero residues on each fiber")
    require(len(powers(2,5))==4 and len(powers(2,97))==48 and 5 not in powers(2,97),
            "coordinate orbits")

    # Independently solve the two axial signed mass/energy systems within capacities.
    p5=[(a,b) for b in range(-95,96,2) for a in [-1-4*b] if a*a+4*b*b==7373]
    p97=[(a,b,c) for b,c in product(range(-95,96,2), repeat=2) for a in [-1-48*(b+c)]
          if abs(a)<=95 and a*a+48*(b*b+c*c)==9121]
    require(p5==[(-77,19)] and p97==[(95,-1,-1)], "axial profiles")
    require((9216-19-5*19**2)==48*154, "squared shell")
    table=labels()
    first=lag_pairs(table,0,1)
    second=lag_pairs(table,1,1)
    counts=[0,0,0]
    for values in shell():
        counts[0]+=1
        if correlation(values,first)==-19:
            counts[1]+=1
            if correlation(values,second)==-19:
                counts[2]+=1
    require(counts==[2880,64,0], "unexpected lag counts")
    print("Cyclic (9215,4607,2303): 2880 profiles; 64 at lag (0,1); 0 at lag (1,1).")




from collections import Counter
from itertools import product
from math import gcd


def referee_require(condition):
    if not condition:
        raise ArithmeticError("failed period-9215 audit")


def direct_referee_check():
    v, k, lam = 9215, 4607, 2303
    referee_require(v == 5*19*97 and k-lam == 2**8*3**2 and gcd(k, v) == 1)
    referee_require(pow(3,43,v) == 2 and pow(2,48,19) != 1 and pow(2,144,19) == 1)
    referee_require(pow(2,48,5) == pow(2,48,97) == 1)
    referee_require(len({pow(2,i,97) for i in range(48)}) == 48)
    referee_require(len({pow(2,i,5) for i in range(4)}) == 4)
    referee_require(v-4*(k-lam) == 2*k-v == -1)
    squares = {pow(2,i,97) for i in range(48)}
    nonsquare = min(set(range(1,97)) - squares)
    referee_require(nonsquare == 5)
    groups = [[(x*pow(2,j,5)%5,z*pow(2,j,97)%97) for j in range(48)]
              for z in (1,nonsquare) for x in range(5)]
    referee_require(len({cell for group in groups for cell in group}) == 480)
    # A coefficient is a sum of 19 signs, is ±1 mod 3, and its square
    # contributes to the length-ten shell of norm 154 (every other term ≥1).
    alphabet = tuple(t for t in range(-19,20,2) if t%3 and t*t+9 <= 154)
    referee_require(alphabet == (-11,-7,-5,-1,1,5,7,11))
    choices = [s for s in product(alphabet, repeat=5)
               if sum(s) == -1 and sum(t*t for t in s) <= 149]
    counts = Counter()
    for a,b in product(choices, repeat=2):
        if a[0]+b[0] != -2 or sum(x*x for x in a+b) != 154:
            continue
        counts["shell"] += 1
        f = {(i,0):19 for i in range(5)}
        for group,value in zip(groups,a+b):
            f.update((cell,value) for cell in group)
        for shift in ((0,1),(1,1)):
            i,j = shift
            corr = sum(value*f[(x+i)%5,(z+j)%97] for (x,z),value in f.items())
            if corr != -19:
                break
            counts[shift] += 1
    referee_require((counts["shell"],counts[(0,1)],counts[(1,1)]) == (2880,64,0))
    print("period 9215, binary-compatible shell 2880, first shift survivors 64, second shift survivors 0")



if __name__ == "__main__":
    main()
    direct_referee_check()
