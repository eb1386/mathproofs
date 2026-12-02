"""Exact cyclic-character traces in a nonabelian skew difference set of order 27."""

from collections import Counter


def require(claim):
    if not claim:
        raise ArithmeticError("An exact trace check failed")


def cyclotomic_reduce(poly, p, q):
    """Use Phi_q(X)=1+X^b+...+X^((p-1)b), b=q/p and q a p-power."""
    b = q // p
    degree = q - b
    work = list(poly) + [0] * max(0, degree - len(poly))
    for i in range(len(work) - 1, degree - 1, -1):
        coefficient = work[i]
        for j in range(p):
            work[i - degree + b*j] -= coefficient
    return tuple(work[:degree])


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def check(v, p, a, product, subset):
    elems = range(v)
    inverses = [next(j for j in elems if product(i, j) == 0) for i in elems]
    require(0 not in subset and len(subset) == (v-1)//2)
    require(not any(inverses[x] in subset for x in subset))
    require(all(i == 0 or i in subset or inverses[i] in subset for i in elems))
    counts = Counter(product(x, inverses[y]) for x in subset for y in subset)
    require(counts[0] == len(subset) and all(counts[g] == (v-3)//4 for g in range(1,v)))
    sign = [int(x in subset) - int(inverses[x] in subset) for x in elems]
    histogram = Counter()
    order_nine_traces = Counter()
    for h in range(1, v):
        powers = [0]
        while (nxt := product(powers[-1], h)) != 0:
            require(nxt not in powers)
            powers.append(nxt)
        q = len(powers)
        b = q // p
        cosets = []
        unseen = set(elems)
        while unseen:
            representative = min(unseen)
            coset = [product(representative, j) for j in powers]
            require(set(coset) <= unseen)
            unseen.difference_update(coset)
            cosets.append(coset)
        m = len(cosets)
        position = {x: (i, j) for i, C in enumerate(cosets) for j, x in enumerate(C)}
        # Action of every left translation on each right-orbit Fourier vector.
        M = [[[0]*q for _ in range(m)] for _ in range(m)]
        for col, C in enumerate(cosets):
            for g in elems:
                i, j = position[product(g, C[0])]
                require(all(position[product(g,x)] == (i,(j+k)%q) for k,x in enumerate(C)))
                M[i][col][j] += sign[g]
        # Independent trace computation from the signs on conjugates of h^j.
        c = [sum(sign[product(product(C[0], t), inverses[C[0]])] for C in cosets)
             for t in powers]
        require(c[0] == 0 and all(abs(x) <= m for x in c))
        require(c == [sum(M[i][i][j] for i in range(m)) for j in range(q)])
        if q == 9:
            order_nine_traces[tuple(c)] += 1
        tr = cyclotomic_reduce(c, p, q)
        squares = {i*i % p for i in range(1,p)}
        gauss = [0]*q
        for t in range(1, p):
            gauss[t*b] = 1 if t in squares else -1
        root = cyclotomic_reduce(gauss, p, q)
        require(cyclotomic_reduce(multiply(root, root),p,q) == (-p,)+(0,)*(q-b-1))
        scaling, remainder = divmod(c[b], p**a)
        require(remainder == 0 and scaling % 2 == 1 and 0 < abs(scaling) <= m)
        require(tr == tuple(scaling * p**a * x for x in root))
        require(all(c[t*b] == scaling * p**a * gauss[t*b] for t in range(p)))
        # Verify the full restricted operator square entry by entry.
        for i in range(m):
            for j in range(m):
                products = [multiply(M[i][t], M[t][j]) for t in range(m)]
                entry = [sum(column) for column in zip(*products)]
                value = -v if i==j else 0
                require(cyclotomic_reduce(entry,p,q) == (value,)+(0,)*(q-b-1))
        require(q <= p**(a+1))
        histogram[q,scaling] += 1
    return histogram, order_nine_traces


if __name__ == "__main__":
    cyclic, _ = check(7, 7, 0, lambda x,y: (x+y)%7, {1,2,4})
    require(cyclic == {(7,1): 3, (7,-1): 3})
    print("order 7, exponent 7, exact trace multipliers", sorted(cyclic.items()))
    # (x,i)(y,j)=(x+4^i y, i+j) in C9 semidirect C3; code (x,i) by x+9*i.
    def product(g, h):
        return (g%9 + pow(4,g//9,9)*(h%9))%9 + 9*((g//9+h//9)%3)

    require(product(1,9) != product(9,1))
    subset = {2,3,4,8,9,12,14,15,16,17,20,22,26}
    nonabelian, traces = check(27, 3, 1, product, subset)
    require(nonabelian == {(3, -3): 4, (3, 3): 4, (9, -1): 9, (9, 1): 9})
    expected = (0,-1,1,3,-1,1,-3,-1,1)
    require(traces == {expected: 9, tuple(-i for i in expected): 9})
    print("order 27, exponent 9, exact trace multipliers", sorted(nonabelian.items()))
    order_counts = Counter()
    for (order, _), count in nonabelian.items():
        order_counts[order] += count
    print(f"of the {sum(order_counts.values())} nonidentity elements, "
          f"{order_counts[9]} have order 9 and {order_counts[3]} have order 3.")
