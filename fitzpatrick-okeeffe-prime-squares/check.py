"""Exact controls for common symmetry of Williamson-type words of prime-square length."""
from itertools import combinations, product


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def check_words(words):
    n = len(words[0])
    require(len(words) == 4 and all(len(a) == n and set(a) <= {-1, 1}
                                   for a in words), "binary word dimensions")
    def corr(a, b, shift):
        return sum(x * b[(i + shift) % n] for i, x in enumerate(a))
    for k in range(n):
        require(sum(corr(a, a, k) for a in words) == (4*n if k == 0 else 0),
                "summed autocorrelation")
        require(all(corr(a, b, k) == corr(b, a, k) for a, b in combinations(words, 2)),
                "pairwise amicability")
    return [c for c in range(n) if all(a[i] == a[(2*c-i) % n]
                                        for i in range(n) for a in words)]


def exceptional_compressions(p):
    # A common unit multiplier sends the exceptional cosets to ±1 and a sign
    # change makes the +1 fiber positive. All other opposite sums are equal.
    values = tuple(range(-p, p+1, 2))
    checked = 0
    survivors = []
    for independent in product(values, repeat=(p-1)//2):
        row = [0]*p
        row[0], row[1], row[-1] = independent[0], p, -p
        for j in range(2, (p+1)//2):
            row[j] = row[-j] = independent[j-1]
        checked += 1
        square = sum(r*r for r in row)
        if square + 3*p > 4*p*p:
            continue
        # At nontrivial p-th roots, the other three rows vanish. Thus the
        # compressed autocorrelation minus 4p² times the identity is constant.
        if all(sum(row[j]*row[(j+k)%p] for j in range(p)) == square-4*p*p
               for k in range(1, p)):
            survivors.append(tuple(row))
    return checked, survivors


def decode(text):
    return [[1 if c == "+" else -1 for c in line] for line in text.split()]


if __name__ == "__main__":
    # Fitzpatrick and O'Keeffe, Example 2.4, printed first rows.
    example9 = decode("+++++---+ ++++-+-+- +--+++-++ +-++-++-+")
    require(check_words(example9) == [], "exception at length nine")
    print("length 9: all norm and amicability equations hold; common centers = 0")

    # Bright's public enumeration, williamson-25.inequiv, first line.
    example25 = decode("+--++++-+-+----+-+-++++-- +-+---+-++-++++-++-+---+- "
                       "+------+++--++--+++------ ++----+--+--++--+--+----+")
    shifted = [a[-7:] + a[:-7] for a in example25]
    require(check_words(shifted) == [7], "known length-25 positive example")
    print("length 25: shifting a published quadruple by 7 gives the unique center 7")

    for p in (3, 5, 7, 11):
        tested, hits = exceptional_compressions(p)
        require(tested == (p+1)**((p-1)//2), "fiber profile coverage")
        require(len(hits) == (2 if p == 3 else 0), "exceptional compression count")
        require(all(all(abs(x) == p for x in row) for row in hits), "pure fibers")
        print(f"p = {p}: {tested} exceptional compression profiles, {len(hits)} survive")
    print("p = 5: a pure word would contribute 125 to a total of 100")
