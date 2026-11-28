"""Exact certificates for the period 4355 obstruction. Python 3, standard library."""

from math import gcd, isqrt


def prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def nonzero_orbits(prime_order, multiplier):
    remaining = set(range(1, prime_order))
    orbits = []
    while remaining:
        start = min(remaining)
        orbit = {start}
        point = start * multiplier % prime_order
        while point != start:
            assert point not in orbit
            orbit.add(point)
            point = point * multiplier % prime_order
        assert orbit <= remaining
        remaining -= orbit
        orbits.append(orbit)
    return orbits


def polynomial_remainder(dividend, divisor, p):
    result = [a % p for a in dividend]
    while result and not result[-1]:
        result.pop()
    inv = pow(divisor[-1], -1, p)
    while len(result) >= len(divisor):
        offset = len(result) - len(divisor)
        scale = inv * result[-1] % p
        for i, coefficient in enumerate(divisor):
            result[i + offset] = (result[i + offset] - scale * coefficient) % p
        while result and not result[-1]:
            result.pop()
    return result


def polynomial_gcd(a, b, p):
    while b:
        a, b = b, polynomial_remainder(a, b, p)
    return [(c * pow(a[-1], -1, p)) % p for c in a]


def check():
    v, k, lam = 4355, 2177, 1088
    assert v == 65 * 67 and 65 == 5 * 13
    assert all(prime(p) for p in (3, 5, 11, 13, 67))
    assert 2 * k - v == -1 and k * (k - 1) == lam * (v - 1)
    assert gcd(k, v) == 1 and k - lam == 3**2 * 11**2
    assert pow(11, 51, 67) == 3 and pow(3, 11, 67) == 66
    assert pow(3, 12, v) == pow(11, 84, v) == 131
    assert 131 % 65 == 1
    orbits = nonzero_orbits(67, 131)
    assert [len(orbit) for orbit in orbits] == [11] * 6
    assert all({-z % 67 for z in orbit} in orbits for orbit in orbits)
    alpha = [a for a in (-66, 66) if (-1 + 66 * a) % 67 == 0]
    assert alpha == [66] and (-1 + 66 * alpha[0]) // 67 == 65
    assert (-1 - 65) == 22 * (-3)
    assert 65 + 44 * (-3) == -67
    assert 4356 == 22**2 * 9 and 9 % 11 != 0
    assert len(nonzero_orbits(67, 11)) == 1
    assert pow(3, 5, 11) == 1 and 3 % 11 != 1
    assert sum(pow(3, x, 11) for x in range(65)) % 11 == 0

    # Independent Rabin certificate for Phi_67 over F_11.  Since X^67 = 1
    # modulo Phi_67, each Frobenius power of X reduces to a small monomial.
    phi = [1] * 67
    assert pow(11, 66, 67) == 1
    for divisor in (2, 3, 11):
        exponent = pow(11, 66 // divisor, 67)
        poly = [0] * (exponent + 1)
        poly[exponent] = 1
        poly[1] -= 1
        assert polynomial_gcd(phi, poly, 11) == [1]
    print("period 4355, order 1089, zero fiber 65, orbit length 11, trace norm 9")


if __name__ == "__main__":
    check()
