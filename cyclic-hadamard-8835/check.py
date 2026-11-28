"""Exact arithmetic for the cyclic Paley–Hadamard difference-set case v=8835."""
from itertools import product
from math import gcd, isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("failed cyclic difference-set check")


def multiplier_orbits(modulus):
    unseen = set(range(modulus))
    orbits = []
    while unseen:
        x = min(unseen)
        orbit = []
        while x in unseen:
            unseen.remove(x)
            orbit.append(x)
            x = (47 * x) % modulus
        orbits.append(orbit)
    return orbits


def main():
    v, k, lam = 8835, 4417, 2208
    require(v == 15*19*31 and k*(k-1) == lam*(v-1))
    require(k-lam == 47**2 and gcd(47, v) == gcd(46, v) == 1)
    require(2*k-v == -1 and v-4*(k-lam) == -1)
    groups = multiplier_orbits(15)
    require([min(g) for g in groups] == [0, 1, 3, 5, 7])
    require([len(g) for g in groups] == [1, 4, 4, 2, 4])
    require(set(map(len, multiplier_orbits(19)[1:])) == {9})
    require(set(map(len, multiplier_orbits(31)[1:])) == {5})
    for m, u, w in ((3, -63, 31), (5, 75, -19)):
        require(len(multiplier_orbits(m)) == 2)
        require(u+(m-1)*w == -1 and (u-w)**2 == v+1)
        require((-(u-w)+1) % m != 0)

    norms = []
    profiles = set()
    for z in range(0, 49, 2):
        square = 188**2 - 15*z*z
        x_abs = isqrt(square)
        if x_abs*x_abs != square:
            continue
        norms.append((z, x_abs))
        for x in {x_abs, -x_abs}:
            a, rem = divmod(187+4*x, 15)
            if rem:
                continue
            c, d = (-63-a)//4, (75-a)//2
            for diff in {z, -z}:
                b = (-19-c+diff)//2
                e = -19-c-b
                require(b-e == diff and a+4*c == -63 and a+2*d == 75)
                profile = a,b,c,d,e
                word = [0]*15
                for entry, group in zip(profile, groups):
                    for i in group:
                        word[i] = entry
                require(sum(word) == -1)
                for s in range(15):
                    autocorrelation = sum(a*word[(j+s)%15] for j,a in enumerate(word))
                    require(autocorrelation == (8247 if s == 0 else -589))
                profiles.add(profile)
    require(norms == [(0,188), (48,28)])
    require(profiles == {(5,-25,-17,35,23), (5,23,-17,35,-25)})
    residues = {(a+9*b+9*c)%5 for a,b,c in product((-1,1), repeat=3)}
    require(residues == {1,2,3,4} and all(p[0]%5 not in residues for p in profiles))
    print("period 8835, two signed profiles, zero fiber 5, allowed residues 1 2 3 4 modulo 5")


if __name__ == "__main__":
    main()
