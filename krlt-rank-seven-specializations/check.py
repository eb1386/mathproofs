"""Exact finite-field checks for the rank-seven specialization theorem."""

from array import array
from itertools import product


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Field:
    def __init__(self, relation):
        self.m = len(relation)
        self.q = 3**self.m
        digits = [tuple(x // 3**i % 3 for i in range(self.m)) for x in range(self.q)]
        def pack(a):
            return sum((t % 3) * 3**i for i, t in enumerate(a))
        self.add = [[pack([a+b for a,b in zip(x,y)]) for y in digits] for x in digits]
        self.neg = [pack([-a for a in x]) for x in digits]
        self.mul = []
        for x in digits:
            row = []
            for y in digits:
                coeff = [0] * (2*self.m-1)
                for i, j in product(range(self.m), repeat=2):
                    coeff[i+j] += x[i]*y[j]
                for z in range(2*self.m-2, self.m-1, -1):
                    for j, c in enumerate(relation):
                        coeff[z-self.m+j] += coeff[z]*c
                row.append(pack(coeff[:self.m]))
            self.mul.append(row)
        self.chi = [(0, 1, -1)[self.power(x, (self.q-1)//2)] for x in range(self.q)]
        self.trace = []
        for x in range(self.q):
            acc = 0
            for k in range(self.m):
                acc = self.add[acc][self.power(x,3**k)]
            require(acc in (0,1,2), "base-field trace")
            self.trace.append(acc)
        require(self.chi.count(1) == self.chi.count(-1) == (self.q-1)//2, "numbers of squares and nonsquares")

    def power(self, x, n):
        result = 1
        while n:
            if n & 1:
                result = self.mul[result][x]
            x = self.mul[x][x]
            n >>= 1
        return result


def cyclo(hist):
    return hist[0]-hist[2], hist[1]-hist[2]


def cmul(x, y):
    a,b = x
    c,d = y
    return a*c-b*d, a*d+b*c-b*d


def check(field):
    F = field
    q, add, mul, neg = F.q, F.add, F.mul, F.neg
    elems = range(q)
    nonsquare = F.chi.index(-1)
    def pair_mul(x, y):
        a,b = x
        c,d = y
        return add[mul[a][c]][mul[nonsquare][mul[b][d]]], add[mul[a][d]][mul[b][c]]
    def pair_power(x, n):
        val = (1,0)
        for _ in range(n):
            val = pair_mul(val,x)
        return val
    # Store real parts and quadratic character (via the norm) of each
    # element of the quadratic extension. Only the real part enters its trace.
    quadratic = []
    for a,b in product(elems, repeat=2):
        val = (a,b)
        norm = add[mul[a][a]][neg[mul[nonsquare][mul[b][b]]]]
        quadratic.append((a,pair_power(val,5)[0],pair_power(val,7)[0],F.chi[norm]))
    gauss_hist = [0,0,0]
    for x in elems:
        gauss_hist[F.trace[x]] += F.chi[x]
    gauss = cyclo(gauss_hist)
    phases = ((1,0),(0,1),(-1,-1))
    for s in elems:
        phase = [add[F.power(x,7)][mul[s][F.power(x,5)]] for x in elems]
        cube_sum = [0,0]
        exterior = []
        for t in elems:
            hist = [0,0,0]
            for x in elems:
                hist[F.trace[add[phase[x]][mul[t][x]]]] += F.chi[x]
            first = cyclo(hist)
            cube = cmul(cmul(first,first),first)
            cube_sum[0] += cube[0]
            cube_sum[1] += cube[1]
            hist2 = [0,0,0]
            for x,x5,x7,chi in quadratic:
                re = add[add[x7][mul[s][x5]]][mul[t][x]]
                hist2[F.trace[neg[re]]] += chi  # absolute trace via 2*Re
            second = cyclo(hist2)
            square = cmul(first,first)
            doubled = tuple(a+b for a,b in zip(square,second))
            require(all(x%2 == 0 for x in doubled), "integral exterior trace")
            exterior.append(tuple(x//2 for x in doubled))

        reduced = 0
        for a,h in product(elems,range(3)):
            term = add[mul[F.power(a,6)][add[F.power(a,2)][neg[s]]]][mul[h][a]]
            reduced += F.chi[term]
        require(tuple(cube_sum) == tuple(q*reduced*x for x in gauss), "third-moment identity")

        spectrum = []
        for u in elems:
            transformed = [0,0]
            for t, val in enumerate(exterior):
                factor = phases[F.trace[neg[mul[t][u]]]]
                part = cmul(factor,val)
                transformed[0] += part[0]
                transformed[1] += part[1]
            A = neg[mul[u][add[F.power(u,2)][s]]]
            B = add[add[neg[F.power(u,5)]][mul[s][F.power(u,3)]]][neg[F.power(u,q//3)]]
            C = phase[u]
            hist = [0,0,0]
            for v in elems:
                value = add[add[C][mul[B][v]]][mul[A][F.power(v,2)]]
                hist[F.trace[value]] += F.chi[v]
            require(tuple(transformed) == tuple(q*x for x in cyclo(hist)), "exterior-square Fourier coefficient")
            spectrum.append(tuple(transformed))
            if u and A == B == 0:
                require(F.power(s,7) == 2, "exceptional parameter equation")
        if s == 2:
            require(all(spectrum[u] == spectrum[add[u][1]] for u in elems), "period one at minus one")

    if q == 27:
        zero, one = (0,0), (1,0)
        possible = {}
        negative_roots = set()
        for b in product(elems, repeat=2):
            if pair_power(b, 7) == (2,0):
                negative_roots.add(b)
            if b != zero and pair_power(b, 14) == one:
                x,y = pair_power(b, 2)
                s = neg[x], neg[y]
                possible[s] = possible.get(s, 0) + 1
        require(set(possible) == negative_roots and len(possible) == 7, "seven exceptional coefficients")
        require(set(possible.values()) == {2}, "two nonzero periods per exceptional coefficient")


def check_all_seven():
    """Compute original Frobenius traces and their exterior-square support over F729."""
    q = 729
    elements = range(q)
    places = [3**i for i in range(6)]
    digits = [tuple(x // p % 3 for p in places) for x in elements]
    add = [
        array("H", (sum(p * ((a+b) % 3) for p, a, b in zip(places, x, y))
                    for y in digits)) for x in digits
    ]
    neg = [add[x][x] for x in elements]

    # z^6 = 1 + z + 2z^2 + z^4. Verify that its 728 powers exhaust F729*.
    relation = (1, 1, 2, 0, 1, 0)
    powers = []
    current = 1
    for _ in range(q-1):
        powers.append(current)
        row = digits[current]
        shifted = (0,) + row[:-1]
        current = sum(p * ((u + row[-1]*v) % 3)
                      for p, u, v in zip(places, shifted, relation))
    require(current == 1 and set(powers) == set(range(1, q)), "primitive field generator")
    logs = [0]*q
    for i, x in enumerate(powers):
        logs[x] = i
    mul = [array("H", (powers[(logs[x]+logs[y]) % (q-1)] if x and y else 0
                       for y in elements)) for x in elements]

    def power(x, n):
        return powers[n*logs[x] % (q-1)] if x else 0

    square = [power(x, 2) for x in elements]
    cube = [power(x, 3) for x in elements]
    fifth = [power(x, 5) for x in elements]
    seventh = [power(x, 7) for x in elements]
    chi = [0] + [1-2*(logs[x] % 2) for x in range(1, q)]
    trace = []
    for x in elements:
        y, total = x, 0
        for _ in places:
            total = add[total][y]
            y = cube[y]
        require(total in (0, 1, 2), "absolute trace in the prime field")
        trace.append(total)
    trace_product = [bytes(trace[entry] for entry in row) for row in mul]
    n = powers[1]
    require(chi[n] == -1, "quadratic extension parameter")

    # In F729[w], w^2=n. For a+bw put h=n*b^2. Store real fifth powers,
    # absolute base traces of real seventh powers, and characters of the norms.
    hvals = [mul[n][square[b]] for b in elements]
    quadratic_rows = []
    for a in elements:
        real_fifths = array("H")
        real_seventh_traces = []
        weights = []
        for h in hvals:
            fifth_power = add[add[fifth[a]][mul[cube[a]][h]]][neg[mul[a][square[h]]]]
            seventh_power = add[add[seventh[a]][neg[mul[cube[a]][square[h]]]]][mul[a][cube[h]]]
            real_fifths.append(fifth_power)
            real_seventh_traces.append(trace[seventh_power])
            weights.append(chi[add[square[a]][neg[h]]])
        quadratic_rows.append((real_fifths, bytes(real_seventh_traces), weights))

    # Representatives are sufficient: cubing sends (s,t,b) to (s^3,t^3,b^3)
    # and preserves traces, characters, and the predicted period equation.
    seen = set()
    cardinalities = {1: 0, 3: 0}
    for s in elements:
        if s in seen:
            continue
        orbit = set()
        y = s
        while y not in orbit:
            orbit.add(y)
            y = cube[y]
        seen.update(orbit)
        ts = trace_product[s]
        base_phase = bytes((trace[seventh[a]] + ts[fifth[a]]) % 3 for a in elements)
        by_trace = []
        for real_fifths, real_seventh_traces, weights in quadratic_rows:
            hist = [0]*5
            for f, g, weight in zip(real_fifths, real_seventh_traces, weights):
                hist[ts[f]+g] += weight
            by_trace.append((hist[0]+hist[3], hist[2], hist[1]+hist[4]))
        support = []
        for t in elements:
            linear = trace_product[t]
            h1 = sum(weight for p, u, weight in zip(base_phase, linear, chi) if (p+u) % 3 == 0)
            h2 = sum(row[u] for row, u in zip(by_trace, linear))
            # Both absolute field degrees are even. Pairing opposite inputs gives
            # S_j = 3*h_j/2. Twice the raw exterior-square trace is S_1^2+S_2.
            require(h1 % 2 == h2 % 2 == 0, "even signed trace-zero masses")
            if (3*h1//2)**2 + 3*h2//2:
                support.append(t)
        annihilator = {b for b in elements if all(trace_product[b][t] == 0 for t in support)}
        predicted = {0} | {b for b in range(1, q) if power(b, 14) == 1 and neg[square[b]] == s}
        require(annihilator == predicted, f"exterior-square support at coefficient {s}")
        cardinalities[len(annihilator)] += len(orbit)
    require(len(seen) == q and cardinalities == {1: 722, 3: 7}, "all coefficient orbits")


if __name__ == "__main__":
    for relation in ([0], [2, 0], [1, 1, 0]):
        check(Field(relation))
    check_all_seven()
    print("729 coefficients: 7 with two nonzero Fourier periods, 722 with none")
