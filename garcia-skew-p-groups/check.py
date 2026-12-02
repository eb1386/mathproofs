"""Exact examples for the odd-dimensional determinant obstruction. Python 3.10+."""

from collections import Counter
from math import isqrt, prod


def require(claim, message):
    if not claim:
        raise ArithmeticError(message)


def semidirect(m, action):
    """C_m ⋊ C_3. The label x+m*s represents (x,s)."""
    require(pow(action, 3, m) == 1 and action % m != 1, "invalid action")
    return [[(i % m + pow(action, i // m, m) * (j % m)) % m
             + m * ((i // m + j // m) % 3) for j in range(3*m)] for i in range(3*m)]


def inverse_table(group):
    return [row.index(0) for row in group]


def signed_set(group, members):
    inv = inverse_table(group)
    return [int(x in members) - int(inv[x] in members) for x in range(len(group))]


def differences(group, members):
    inv = inverse_table(group)
    return Counter(group[x][inv[y]] for x in members for y in members)


def square(group, coefficients):
    answer = [0] * len(group)
    for i, row in enumerate(group):
        for j, target in enumerate(row):
            answer[target] += coefficients[i] * coefficients[j]
    return answer


def right_cycles(group, h, p):
    cycles = []
    locations = {}
    for x in range(len(group)):
        if x in locations:
            continue
        y = x
        orbit = []
        for t in range(p):
            require(y not in locations, "short or overlapping orbit")
            locations[y] = (len(cycles), t)
            orbit.append(y)
            y = group[y][h]
        require(y == x, "right orbit does not close")
        cycles.append(orbit)
    # Verify directly that left action on each right cycle is a cyclic shift.
    # Hence it preserves each Fourier mode, even for a nonnormal subgroup.
    for row in group:
        for cycle in cycles:
            target, shift = locations[row[cycle[0]]]
            require(all(row[y] == cycles[target][(t+shift) % p]
                        for t, y in enumerate(cycle)), "shift mismatch")
    return cycles, locations


# Integer coordinates a+b*w in Z[w], w²+w+1=0.
def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def determinant(matrix):
    """Expand one row at a time and combine terms with the same used columns."""
    terms = {0: (1, 0)}
    for row in matrix:
        updated = {}
        for used, coefficient in terms.items():
            for j, value in enumerate(row):
                if used & (1 << j):
                    continue
                term = times(coefficient, value)
                if (used >> (j+1)).bit_count() % 2:
                    term = (-term[0], -term[1])
                key = used | (1 << j)
                updated[key] = add(updated.get(key, (0, 0)), term)
        terms = updated
    return terms[(1 << len(matrix))-1]


def pfaffian(matrix):
    if not matrix:
        return 1
    total = 0
    for j in range(1, len(matrix)):
        other = [k for k in range(1, len(matrix)) if k != j]
        minor = [[matrix[k][l] for l in other] for k in other]
        total += (-1)**(j+1)*matrix[0][j]*pfaffian(minor)
    return total


def fixed_space(group, signed, orbits):
    """Check the independent rational fixed-space proof on an actual partition."""
    inv = inverse_table(group)
    sizes = list(map(len, orbits))
    r, v = len(orbits), len(group)
    compressed = []
    for source in orbits:
        rows = [[sum(signed[group[x][inv[y]]] for y in target) for target in orbits]
                for x in source]
        require(all(row == rows[0] for row in rows), "non-equitable orbit partition")
        compressed.append(rows[0])
    skew = [[sizes[i] * compressed[i][j] for j in range(r)] for i in range(r)]
    for i in range(r):
        require(sum(compressed[i]) == 0, "constants should be killed")
        for j in range(r):
            require(skew[i][j] == -skew[j][i], "weighted skew symmetry failed")
            require(sum(compressed[i][k]*compressed[k][j] for k in range(r))
                    == sizes[j]-v*int(i == j), "wrong orbit square")
    expected = v**((r-1)//2)*prod(sizes)
    for j in range(r):
        other = [k for k in range(r) if k != j]
        minor = [[skew[i][k] for k in other] for i in other]
        require(v*pfaffian(minor)**2 == expected, "principal Pfaffian failed")
    return abs(pfaffian([row[1:] for row in skew[1:]]))


def nonabelian_control():
    group = semidirect(9, 4)
    members = {2, 3, 4, 8, 9, 12, 14, 15, 16, 17, 20, 22, 26}
    inv = inverse_table(group)
    require(members.isdisjoint(inv[x] for x in members) and len(members) == 13,
            "skew partition failed")
    diff = differences(group, members)
    require([diff[x] for x in range(27)] == [13] + [6]*26, "wrong differences")
    signed = signed_set(group, members)
    require(square(group, signed) == [-26] + [1]*26, "wrong signed square")
    require(any(signed[group[9][x]] != signed[group[x][9]] for x in range(27)),
            "control must use a noncentral signed element")
    require(group[group[1][9]][inv[1]] not in {0, 9, group[9][9]},
            "order-three subgroup used for the control should be nonnormal")

    roots = [(1, 0), (0, 1), (-1, -1)]
    require(add(add(roots[0], roots[1]), roots[2]) == (0, 0), "sum of roots")
    counts = Counter()
    for h in range(1, 27):
        if group[group[h][h]][h] != 0:
            continue
        cycles, locations = right_cycles(group, h, 3)
        dim = len(cycles)
        require(fixed_space(group, signed, cycles) == 3**9, "wrong order-27 Pfaffian")
        matrix = [[(0, 0)]*dim for _ in range(dim)]
        for col, cycle in enumerate(cycles):
            for g, coefficient in enumerate(signed):
                row, t = locations[group[g][cycle[0]]]
                matrix[row][col] = add(matrix[row][col], times((coefficient, 0), roots[t]))
        for i in range(dim):
            for j in range(dim):
                entry = (0, 0)
                for k in range(dim):
                    entry = add(entry, times(matrix[i][k], matrix[k][j]))
                require(entry == (-27*int(i == j), 0), "restricted square failed")
        det = determinant(matrix)
        normalizer = (-27)**((dim-1)//2)
        require(all(c % normalizer == 0 for c in det), "normalization failed")
        root = tuple(c // normalizer for c in det)
        require(times(root, root) == (-27, 0), "determinant root failed")
        counts[root] += 1
    require(counts == {(3, 6): 4, (-3, -6): 4}, "unexpected determinant counts")
    print("order 27, nonabelian: 8 order-three elements, 8 exact 9-by-9 determinants")
    print("normalized determinants: 4 each of +/-(3+6w), w^2+w+1=0")


def mixed_order_control():
    group = semidirect(49, 18)
    size = len(group)
    require(all(any(row[j] != group[j][i] for j in range(size))
                for i, row in enumerate(group) if i != 0), "center should be trivial")
    p, prime, root = 7, 29, 7
    cycles, _ = right_cycles(group, 7, p)
    require(pow(root, p, prime) == 1 and root != 1, "wrong eigenvalue")
    require(sum(pow(root, j, prime) for j in range(p)) % prime == 0,
            "group sum must annihilate the eigenbasis")
    dim = len(cycles)
    require((size, dim) == (147, 21), "wrong dimension")
    determinant_square = pow(-size, dim, prime)
    squares = {x*x % prime for x in range(prime)}
    require((-size) % prime not in squares and determinant_square not in squares,
            "finite-field obstruction did not apply")
    # The p=3 cyclotomic test alone permits sqrt(-147) = 7(1+2w).
    require(times((7, 14), (7, 14)) == (-147, 0), "p=3 should pass")
    # In the unweighted 21-orbit compression every principal cofactor must
    # equal v^10/21 and be a square, by skew symmetry.
    cofactor, rem = divmod(size**((dim-1)//2), dim)
    require(rem == 0 and isqrt(cofactor)**2 != cofactor, "cofactor obstruction failed")
    print(f"order 147, centerless C49 semidirect C3: 21 right cycles of length 7; "
          f"determinant square would be {determinant_square} modulo 29 (a nonsquare)")
    print(f"order 147 rational control: expected principal cofactor {cofactor:,} is nonsquare")


def hypothesis_controls():
    # An ordinary (15,7,3) difference set in a mixed-order group.
    group = [[(i+j) % 15 for j in range(15)] for i in range(15)]
    members = {1, 2, 3, 5, 6, 9, 11}
    for t in range(15):
        translated = {(x+t) % 15 for x in members}
        diff = differences(group, translated)
        require([diff[x] for x in range(15)] == [7] + [3]*14, "wrong control")
        require(square(group, signed_set(group, translated)) != [-14]+[1]*14,
                "ordinary difference set should fail the signed square")
    # A two-dimensional square root of a scalar nonsquare exists over F_29.
    matrix = ((0, -147), (1, 0))
    require(all(sum(matrix[i][k]*matrix[k][j] for k in range(2)) % 29
                == (-147*int(i == j)) % 29 for i in range(2) for j in range(2)),
            "even-dimensional control failed")
    # Multiplication by 2 on the seven-point Paley tournament has one fixed
    # point and two orbits of length three, testing unequal orbit sizes.
    paley = [[(i+j) % 7 for j in range(7)] for i in range(7)]
    wins = {1, 2, 4}
    require(wins.isdisjoint((-x) % 7 for x in wins) and
            wins | {(-x) % 7 for x in wins} == set(range(1, 7)), "wrong directions")
    counts = differences(paley, wins)
    require([counts[i] for i in range(7)] == [3]+[1]*6, "wrong seven-point differences")
    neighborhoods = [{(i+x) % 7 for x in wins} for i in range(7)]
    require(all(len(neighborhoods[i] & neighborhoods[j]) == 1
                for i in range(7) for j in range(i)), "wrong common wins")
    print("on 7 seats, beat the players 1, 2 and 4 places clockwise; "
          "every pair has 1 common win.")
    sign = signed_set(paley, wins)
    require(fixed_space(paley, sign, [[0], [1, 2, 4], [3, 6, 5]]) == 3,
            "unequal orbit control failed")
    require(fixed_space(paley, sign, [list(range(7))]) == 1,
            "one-orbit boundary failed")
    print("controls: 15 ordinary difference-set translates fail the signed identity; "
          "the even-dimensional scalar-square control passes")


if __name__ == "__main__":
    nonabelian_control()
    mixed_order_control()
    hypothesis_controls()
