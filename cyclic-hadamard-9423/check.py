"""Reproduce the full multiplier and row norm obstruction at period 9423."""
from itertools import product
from math import gcd, isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("failed period-9423 certificate")


def main():
    v, k, lam, t = 9423, 4711, 2355, 1135
    p, q = 27, 349
    require(v == p*q and k*(k-1) == lam*(v-1) and v-4*(k-lam) == -1)
    require(k-lam == 2**2*19*31 and gcd(k,v) == gcd(t,v) == 1)
    require(gcd(k-lam,v) == 1 and k-lam > lam)
    for base, power in ((2,720), (19,39), (31,18)):
        require(pow(base,power,v) == t)
        for exponent in (9423, 3141, 1047):
            require(v % exponent == 0 and pow(base,power,exponent) == t % exponent)
    require(t % p == 1 and t % q == 88)
    unseen = set(range(q))
    orbits = []
    while unseen:
        x = min(unseen)
        size = 0
        while x in unseen:
            unseen.remove(x)
            size += 1
            x = t*x % q
        orbits.append(size)
    require(orbits == [1]+[29]*12)
    norm = v-(q-1)
    sizes = {abs(2*(29*j+e)-q) for j,e in product(range(13),range(2))
             if abs(2*(29*j+e)-q) <= isqrt(norm)}
    require(norm == 9075 and sizes == {1,57,59})
    require((57**2-1,59**2-1,norm-27) == tuple(232*x for x in (14,15,39)))
    require(all(14*a+15*b != 39 for a,b in product(range(28), repeat=2)))
    print("period 9423, multiplier 1135, 27 squared row sums total 9075, zero compatible profiles")


if __name__ == "__main__":
    main()
