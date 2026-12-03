"""Exact controls for the partially transposed array of Conjecture 5.1(a)."""
from itertools import combinations, product


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def binary_arrays(n):
    """Count all ordered binary circulant-block inputs with orthogonal rows."""
    words = range(1 << n)
    mask = (1 << n) - 1
    sums = [n - 2 * x.bit_count() for x in words]
    rotate = [[((x << k) | (x >> (n-k))) & mask for k in range(n)] for x in words]
    rev = [sum(((x >> ((-j) % n)) & 1) << j for j in range(n)) for x in words]
    passed = 0
    for w,x,y,z in product(words, repeat=4):
        a,b,c,d = sums[w],sums[x],sums[y],sums[z]
        # Necessary on block-constant vectors, before testing the full Gram matrix.
        if a*d != b*c or a*a+b*b+c*c+d*d != 4*n:
            continue
        rw,rx,ry,rz = rev[w],rev[x],rev[y],rev[z]
        blocks = ((w,x,y,z), (x,mask^w,z,mask^y),
                  (ry,rz,mask^rw,mask^rx), (rz,mask^ry,mask^rx,rw))
        rows = [sum(rotate[col][k] << (j*n) for j,col in enumerate(row))
                for row in blocks for k in range(n)]
        if all((r ^ s).bit_count() == 2*n for r,s in combinations(rows,2)):
            passed += 1
    return passed


def shift_sums(n):
    """All first-shift autocorrelations among rows obeying the row-sum bound."""
    mask = (1 << n) - 1
    correlations = set()
    for row in range(1 << n):
        if (n - 2*row.bit_count())**2 > 4*n:
            continue
        shifted = ((row << 1) | (row >> (n-1))) & mask
        correlations.add(n - 2*(row ^ shifted).bit_count())
    return {a+b for a,b in product(correlations, repeat=2)}


def main():
    for n, expected in ((3,0), (4,640), (5,0)):
        count = binary_arrays(n)
        require(count == expected, f"unexpected full Gram count at block length {n}")
        print(f"block length {n}: {count:,} arrays among {2**(4*n):,} ordered inputs")
    sums = shift_sums(17)
    require(sums == set(range(-30,27,4)), "incorrect first-shift spectrum at 17")
    require(all(s % 17 for s in sums), "multiple of 17 in spectrum")
    print("at p = 17 the first-shift sums run from -30 to 26 in steps of 4")
    print("0 are divisible by 17")


if __name__ == "__main__":
    main()
