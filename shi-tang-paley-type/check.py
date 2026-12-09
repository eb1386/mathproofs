"""Exact four-column type of the Paley matrix on the projective line over GF(3^11)."""
from collections import Counter
from math import isqrt


DEGREE = 11
Q = 3**DEGREE
# A primitive cubic root modulo this prime provides a small integral transform.
MOD = 786433


def require(condition, why):
    if not condition:
        raise ValueError(why)


def field_signs():
    # In F_3[t]/(t^11-t^2-2), base-three digits are coefficients.
    # Seeing every nonzero residue in one power cycle proves this quotient is a field.
    f = [0] * Q
    a = 1
    for i in range(Q - 1):
        require(a != 0 and f[a] == 0, "short generator cycle")
        f[a] = 1 if i % 2 == 0 else -1
        carry, a = divmod(3 * a, Q)
        digit = a // 9 % 3
        a += (2 * carry % 3) + 9 * ((digit + carry) % 3 - digit)
    require(a == 1 and all(f[1:]), "field enumeration")
    f[0] = 1  # Paley diagonal
    return f


def subtract(a, b):
    ans = 0
    place = 1
    while a or b:
        a, u = divmod(a, 3)
        b, v = divmod(b, 3)
        ans += ((u - v) % 3) * place
        place *= 3
    return ans


def transform(values, omega):
    omega2 = omega * omega % MOD
    out = values.copy()
    step = 1
    while step < len(out):
        for block in range(0, len(out), 3 * step):
            for i in range(block, block + step):
                j, k = i + step, i + 2 * step
                a, b, c = out[i], out[j], out[k]
                out[i] = (a + b + c) % MOD
                out[j] = (a + omega * b + omega2 * c) % MOD
                out[k] = (a + omega2 * b + omega * c) % MOD
        step *= 3
    return out


def correlations(f):
    require(all(MOD % i for i in range(2, isqrt(MOD) + 1)), "transform prime")
    omega = next(i for i in range(2, MOD) if (i*i + i + 1) % MOD == 0)
    a = [f[x] * f[x - x % 3 + (x % 3 - 1) % 3] for x in range(Q)]
    # f(-x) = -f(x) except at zero, as q is 3 modulo four.
    b = [1] + [-v for v in f[1:]]
    left, right = transform(a, omega), transform(b, omega)
    inv = pow(Q, -1, MOD)
    out = transform([x*y % MOD for x,y in zip(left, right)], omega**2 % MOD)
    require(MOD > 2 * Q, "signed reconstruction")
    for i, x in enumerate(out):
        x = x * inv % MOD
        value = x if 2*x < MOD else x - MOD
        require(abs(value) <= Q, "correlation range")
        out[i] = 1 - value  # contribution of the row at infinity is +1
    return out


def predicted_and_corrected(q, p):
    n = q + 1
    t = 4 * (isqrt(4*q) // 4)
    needs_four = (n-t) % 8 == 4
    predicted_max = t + (4 if needs_four else 0)
    missing = t > 0 and t % p == 0 and needs_four
    return (n-predicted_max)//8, (n-predicted_max)//8 + int(missing)


def first_failure(limit):
    is_prime = bytearray([1]) * (limit+1)
    is_prime[:2] = bytes(2)
    for k in range(2, isqrt(limit)+1):
        if is_prime[k]:
            is_prime[k*k::k] = bytes((limit-k*k)//k+1)
    failures = []
    composites = 0
    for p in range(3, limit+1, 4):
        if not is_prime[p]:
            continue
        q = p
        while q <= limit:
            composites += int(q != p)
            predicted, corrected = predicted_and_corrected(q,p)
            if predicted != corrected:
                failures.append(q)
            q *= p*p
    require(failures == [Q] and composites == 14, "first failing prime power")
    print(f"nonprime admissible field orders through {limit} = {composites}")


def small_controls():
    from itertools import combinations

    for p in (3, 7, 11, 19, 23, 31, 43, 47):
        squares = {x*x % p for x in range(1,p)}
        # Set bits for negative entries. Last bit is the row at infinity.
        columns = [(1 << p)-1]  # column at infinity has minus on finite rows
        for y in range(p):
            columns.append(sum(1 << x for x in range(p)
                               if x != y and (x-y) % p not in squares))
        observed = {abs(p+1-2*(a^b^c^d).bit_count())
                    for a,b,c,d in combinations(columns,4)}
        predicted, corrected = predicted_and_corrected(p,p)
        require(max(observed) == p+1-8*corrected and predicted == corrected,
                "literal small matrix control")
    print("eight small prime fields: direct all-column maxima match the formula")


def main():
    f = field_signs()
    sums = correlations(f)
    counts = Counter(map(abs, sums[2:]))
    maximum = max(counts)
    witness = next(i for i in range(2, Q) if abs(sums[i]) == maximum)
    direct = 1 - sum(f[x] * f[subtract(x, 1)] * f[subtract(x, witness)] for x in range(Q))
    require(direct == sums[witness], "direct four-column witness")
    require(all(v % 8 == (Q+1) % 8 for v in counts), "four-column congruence")
    predicted = (Q-3)//8 - isqrt(Q)//4
    actual = (Q+1-maximum)//8
    require(sum(counts.values()) == Q-2 and actual > predicted, "counterexample")
    require((maximum, counts[maximum], witness, direct, predicted, actual) ==
            (836, 297, 105, 836, 22038, 22039), "published values")
    require(predicted_and_corrected(Q,3) == (predicted,actual), "closed formula")
    small_controls()
    first_failure(Q)
    print(f"field order = {Q}, matrix order = {Q+1}")
    print(f"normalized four-column cases = {Q-2}")
    print(f"largest absolute four-column sum = {maximum}, attained in {counts[maximum]} cases")
    print(f"four columns: infinity, 0, 1, {witness}; direct signed sum = {direct}")
    print(f"predicted type = {predicted}, actual type = {actual}")


if __name__ == "__main__":
    main()
