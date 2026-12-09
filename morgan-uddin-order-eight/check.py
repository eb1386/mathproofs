"""Check the order-eight construction and the unrestricted twelve-treatment obstruction."""

from collections import Counter
from itertools import combinations, product


def mul(a, b):
    """Multiply in F2[X]/(X^3+X+1), using the polynomial coefficient bits."""
    value = 0
    for _ in range(3):
        if b & 1:
            value ^= a
        b >>= 1
        a = (a << 1) ^ (0b1011 if a & 4 else 0)
    return value


def trace(a):
    square = mul(a, a)
    return a ^ square ^ mul(square, square)


def construction():
    rows = list(product(range(2), range(8), range(8)))
    colors = [b for b in range(8) if trace(b) == 1]
    columns = []
    for a in range(1, 8):
        columns.append([z ^ mul(a,x) ^ (mul(a,a) if t else 0) for t,x,z in rows])
    for b in colors:
        columns.append([z ^ mul(b,mul(x,x)) for t,x,z in rows])
    return rows, colors, columns


def main():
    rows, colors, columns = construction()
    if colors != [1,3,5,7] or len(columns) != 11:
        raise ValueError("incorrect field trace or number of treatments")
    permutations = 0
    for col in columns:
        for t, value in product(range(2), range(8)):
            for axis in [1,2]:
                entries = [a for r,a in zip(rows,col) if r[0]==t and r[axis]==value]
                if sorted(entries) != list(range(8)):
                    raise ValueError("failed the Latin row or column condition")
                permutations += 1
    treatment_cells = 0
    for a,b in combinations(columns,2):
        counts = Counter(zip(a,b))
        if len(counts)!=64 or set(counts.values())!={2}:
            raise ValueError("failed the treatment-pair balance condition")
        treatment_cells += len(counts)
    print("order = 8, layers = 2, rows = 128, treatment factors = 11")
    print("latin row and column permutations =",permutations)
    print(f"treatment pairs = 55, symbol pairs checked = {treatment_cells}, multiplicity = 2")
    # In a hypothetical twelve-treatment design fix a row and exclude its two
    # full anchor fibers. The fibers have eight rows each and intersect only there.
    n = 128-(8+8-1)
    first = 12*(16-1)
    second = 12*11*(2-1)
    obstruction = second-2*first+2*n
    if min((h-1)*(h-2) for h in range(13))!=0 or (n,first,second,obstruction)!=(113,180,132,-2):
        raise ValueError("incorrect nonexistence certificate")
    print("remaining rows = 113, sum h = 180, sum h(h-1) = 132")
    print("required sum of (h-1)(h-2) =",obstruction)


if __name__ == "__main__":
    main()
