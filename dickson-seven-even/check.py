"""Verify the ternary carry inequality and every additive shift in four fields."""

from itertools import product
from math import isqrt


POTENTIAL = (-2, -1, -2, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0)
# For each polynomial basis, x^m equals the polynomial with these coefficients.
# The multiplicative-orbit check below verifies the field and its generator.
REDUCTIONS = {
    2: (1, 1),
    4: (1, 0, 0, 1),
    8: (1, 1, 1, 0, 2, 1),
    10: (1, 2, 0, 0, 1, 1, 1),
}


def check_carries():
    edges = 0
    for source in range(13):
        for u, v, w in product(range(3), repeat=3):
            target, remainder = divmod(7*u + 5*v + w + source - 1, 3)
            if remainder:
                continue
            if not 0 <= target < 13 or u + v + w < 1 + POTENTIAL[target] - POTENTIAL[source]:
                raise ArithmeticError(("carry", source, target, u, v, w))
            edges += 1
    if edges != 117:
        raise ArithmeticError(("transition count", edges))
    return edges


def add(x, y, multiplier=1):
    value, place = 0, 1
    while x or y:
        x, a = divmod(x, 3)
        y, b = divmod(y, 3)
        value += ((a + multiplier*b) % 3) * place
        place *= 3
    return value


def powers(m):
    q = 3**m
    reduction = sum(c * 3**i for i, c in enumerate(REDUCTIONS[m]))
    value = 1
    result = []
    for _ in range(q-1):
        result.append(value)
        leading, low = divmod(3*value, q)
        value = add(low, reduction, leading)
    if value != 1 or sorted(result) != list(range(1, q)):
        raise ArithmeticError(("nonprimitive polynomial basis", m))
    return result


def dickson_signs(field_powers, parameter_exponent):
    order = len(field_powers)
    signs = [0] * (order+1)
    for i in range(order):
        # D7(x,u) = x^7 - u*x^5 - u^2*x^3 - u^3*x.
        value = field_powers[7*i % order]
        for k in (1, 2, 3):
            exponent = k*parameter_exponent + (7-2*k)*i
            value = add(value, field_powers[exponent % order], -1)
        if not value or signs[value]:
            raise ArithmeticError(("Dickson permutation", parameter_exponent, i, value))
        signs[value] = 1 if i % 2 == 0 else -1
    return signs


def spectrum(entries):
    # Pair (a,b) denotes a+b*omega in Z[omega], omega^2=-1-omega.
    values = [(x, 0) for x in entries]
    stride = 1
    while stride < len(values):
        for block in range(0, len(values), 3*stride):
            for offset in range(stride):
                i = block + offset
                (a, b), (c, d), (e, f) = (values[i+j*stride] for j in range(3))
                values[i] = (a+c+e, b+d+f)
                values[i+stride] = (a-d-e+f, b+c-d-e)
                values[i+2*stride] = (a-c+d-f, b-c+e-f)
        stride *= 3
    return values


def verify_parameter(field, exponent):
    marked = [int(value == 1) for value in dickson_signs(field, exponent)]
    q = len(marked)
    size = sum(marked)
    if marked[0] or 2*size != q-1:
        raise ArithmeticError(("set size", q, exponent, size))
    # For a real indicator, F(|F(indicator)|²)/q gives the exact integer
    # autocorrelation. Its value at t equals its value at -t.
    values = spectrum(marked)
    root = isqrt(q)
    if values[0] != (size, 0) or any(b or abs(2*a+1) != root for a, b in values[1:]):
        raise ArithmeticError(("indicator spectrum", q, exponent))
    squared_norms = [a*a - a*b + b*b for a, b in values]
    correlations = spectrum(squared_norms)
    if correlations[0] != (q*size, 0):
        raise ArithmeticError(("zero shift", q, exponent))
    observed = {True: set(), False: set()}
    for t, (a, b) in enumerate(correlations[1:], start=1):
        count, remainder = divmod(a, q)
        if b or remainder:
            raise ArithmeticError(("nonintegral autocorrelation", q, t))
        if q <= 81:
            direct = sum(1 for x in range(q) if marked[x] and marked[add(x, t)])
            if count != direct:
                raise ArithmeticError(("direct overlap", q, t, count, direct))
        observed[bool(marked[t])].add(count)
    if observed != {True: {(q-5)//4}, False: {(q-1)//4}}:
        raise ArithmeticError(("nonzero shifts", q, exponent, observed))
    return q, size, observed[True].pop(), observed[False].pop()


def main():
    print(f"{check_carries()} carry transitions verified")
    for m in REDUCTIONS:
        field = powers(m)
        # Each field contributes a square parameter and a nonsquare parameter.
        first = verify_parameter(field, 0)
        if verify_parameter(field, 1) != first:
            raise ArithmeticError(("parameter discrepancy", m))
        q, size, inside, outside = first
        noun = "overlap" if inside == 1 else "overlaps"
        print(f"{q:,} points, {size:,} marked: {inside:,} {noun} for each marked shift, "
              f"{outside:,} for each unmarked nonzero shift (both tested parameters)")


if __name__ == "__main__":
    main()
