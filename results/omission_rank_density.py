"""A040. Exact small loss frequencies and finite tail checks, Python 3.11+."""
from fractions import Fraction
from itertools import product
from math import ceil, comb


def bits(x):
    return [1 << j for j in range(x.bit_length()) if x >> j & 1]


def losses(m, d, h):
    labels = bits((1 << m)-1)
    assert len(h) == 1 << m
    for x, y in enumerate(h):
        assert not y & ~x and (x ^ y).bit_count() <= d
        assert all(not h[x-i] & ~y for i in bits(x))
    return [sum(bool((x ^ y) & i) for x, y in enumerate(h)) for i in labels]


def exhaustive(m, d):
    cube = range(1 << m)
    triggers = [x for x in cube if x.bit_count() == d+1]
    subsets = [[j for j, e in enumerate(triggers) if not e & ~x] for x in cube]
    best = count = 0
    # Unions of one winner per trigger maximize losses for this choice.
    for winners in product(*(bits(x) for x in triggers)):
        h = []
        for es in subsets:
            y = 0
            for j in es:
                y |= winners[j]
            h.append(y)
        best = max(best, min(losses(m, d, h)))
        count += 1
    assert count == (d+1)**comb(m, d+1)
    return count, Fraction(best, 1 << (m-1))


def balanced(m, d):
    beaten = [0]*m
    for j in range(d):
        group = list(range(j, m, d))
        q = len(group)
        for r, i in enumerate(group):
            for s, t in enumerate(group):
                if 0 < (s-r) % (q | 1) <= q//2:
                    beaten[i] |= 1 << t
    assert all(bool(beaten[i] & (1 << t)) + bool(beaten[t] & (1 << i))
               == (i % d == t % d) for i in range(m) for t in range(i))
    h = [sum(1 << i for i in range(m) if x >> i & 1 and x & beaten[i])
         for x in range(1 << m)]
    bad = losses(m, d, h)
    assert bad == [1 << (m-1-y.bit_count()) for y in beaten]
    assert max((x ^ y).bit_count() for x, y in enumerate(h)) == d
    assert min(bad)**2 << ((m+d-1)//d) >= 1 << (2*m-2)


if __name__ == "__main__":
    for m in range(2, 6):
        for d in range(1, m):
            n, p = exhaustive(m, d)
            print(f"m={m} d={d} winner choices={n} b={p}")
            if d == 1:
                assert p == Fraction(1, 1 << (m//2))
    for m in range(1, 13):
        for d in range(1, m+1):
            balanced(m, d)
    print("Balanced tournaments, all 1 <= d <= m <= 12. Exact losses checked.")
    # 1 - sqrt(2/3) > 11/60, hence 2^(-(1-sqrt(2/3))) < 881/1000.
    assert Fraction(49, 60)**2 > Fraction(2, 3)
    q = Fraction(881, 1000)
    assert q**60 * 2**11 > 1
    for n, places in [(32, 0), (64, 2), (128, 5), (256, 12), (512, 26)]:
        bound = 2*(q**(n-1)/(1-q) + Fraction(n+2, 2**(n-1)))
        upper = ceil(bound*10**(places+2))
        assert bound < Fraction(upper, 10**(places+2))
        print(f"d=2 n={n} tail < {upper}/10^{places+2}")
