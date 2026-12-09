"""Exact example and parameter checks for the affine span of semibent labels."""


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def walsh(values):
    a = [1 if value == 0 else -1 for value in values]
    step = 1
    while step < len(a):
        for start in range(0,len(a),2*step):
            for i in range(start,start+step):
                a[i],a[i+step] = a[i]+a[i+step],a[i]-a[i+step]
        step *= 2
    return a


def example(n, polynomial):
    q = 1<<n

    def mul(a,b):
        value = 0
        while b:
            if b&1:
                value ^= a
            b >>= 1
            a <<= 1
            if a&q:
                a ^= polynomial
        return value

    assert all(len({mul(i,x) for x in range(q)}) == q for i in range(1,q))
    f = [mul(mul(x,x),x) for x in range(q)]
    normals = [0]
    for a in range(1,q):
        polar = {f[a]^f[x]^f[a^x] for x in range(q)}
        assert len(polar)==q//2
        m, = [m for m in range(1,q)
              if all((m&y).bit_count()%2==0 for y in polar)]
        normals.append(m)
    semibent = []
    for m in range(1,q):
        vals = [(m&fx).bit_count()%2 for fx in f]
        spectrum = walsh(vals)
        amp = max(map(abs,spectrum))
        sb = amp == 1<<(n//2+1)
        assert sb == (normals.count(m)==3)
        if sb:
            semibent.append(m)
    anf = normals.copy()
    for i in range(n):
        for x in range(q):
            if x & (1<<i):
                anf[x] ^= anf[x^(1<<i)]
    assert max(x.bit_count() for x,c in enumerate(anf) if c)==n-2
    assert rank(c for x,c in enumerate(anf) if x.bit_count()==n-2)==n
    dimension = rank(b^semibent[0] for b in semibent)
    assert len(semibent)==(q-1)//3 and dimension==n
    if n==4:
        print("four-bit cube semibent labels =",", ".join(map(str,semibent)))
    print(f"bits = {n}, semibent components = {len(semibent)}, affine dimension = {dimension}")


if __name__ == "__main__":
    for n,polynomial in [(4,0x13),(6,0x43),(8,0x11b)]:
        example(n,polynomial)
    # Each tuple gives the numbers of components of radical dimension 0,2,4,6,8.
    possible = [(766,256,0,0,1)]
    possible += [(702+4*i,320-5*i,i,1,0) for i in range(65)]
    possible += [(682+4*i,341-5*i,i,0,0) for i in range(66)]
    for counts in possible:
        assert sum(counts) == 1023
        assert sum(count * ((1 << dimension) - 1)
                   for count, dimension in zip(counts, (0, 2, 4, 6, 8))) == 1023
    removed = [p for p in possible if 10<=p[1]<11]
    remaining = [p for p in possible if p[1]>=11]
    assert removed == [(950,10,62,1,0)] and min(p[1] for p in remaining)==15
    print("newly excluded ten-bit distribution =", removed[0])
    print("ten-bit lower bound after the published parameter restrictions = 15")
