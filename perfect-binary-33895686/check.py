"""Verify the exact numerical contradiction for the contracted difference set."""

from math import gcd, isqrt


def main():
    v, k, lam = 33_895_686, 16_942_801, 8_468_880
    e, p = 12_786, 71
    assert all(p % d for d in range(2, isqrt(p) + 1))
    assert e == 2*3*2131 and v == e*2651 and gcd(e, p) == 1
    assert pow(p, 355, e) == e-1 and pow(p, 710, e) == 1
    assert k*(k-1) == lam*(v-1)
    assert k-lam == (41*p)**2 and lam == 1680*p*p
    assert (v-2*k)**2 == 3*v-2
    assert v-4*(k-lam) == 2
    assert k == 238_631*p
    square_sum = (k-lam+(v//e)*lam)//(p*p)
    assert (k-lam+(v//e)*lam) == square_sum*p*p
    quotient, remainder = divmod(k//p, e)
    floor_square_sum = (e-remainder)*quotient**2 + remainder*(quotient+1)**2
    assert (quotient, remainder) == (18, 8483)
    assert (square_sum, floor_square_sum, floor_square_sum-square_sum) == (4_455_361, 4_456_535, 1174)
    print(f"n = {v}, required square sum = {square_sum}, integer minimum = {floor_square_sum}")
    print(f"deficit = {floor_square_sum - square_sum}")


if __name__ == "__main__":
    main()
