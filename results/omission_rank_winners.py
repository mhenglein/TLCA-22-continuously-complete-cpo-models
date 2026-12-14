"""A040 winner controls, Python 3.11+. No random search."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def bits(x):
    return [1 << i for i in range(x.bit_length()) if x >> i & 1]


def union_table(m, d, winners):
    assert len(winners) == comb(m, d+1)
    table = []
    for x in range(1 << m):
        y = 0
        if x.bit_count() == d+1:
            y = winners[x]
            assert y in bits(x)
        if x.bit_count() > d+1:
            for i in bits(x):
                y |= table[x-i]
        assert not y & ~x and (x ^ y).bit_count() <= d
        table.append(y)
    return table


def matched():
    # Midpoints modulo five. Each label has two disjoint winning pairs.
    w = {}
    for i in range(5):
        for j in (1, 2):
            e = sum(1 << (x % 5) for x in (i-j, i, i+j))
            assert e not in w
            w[e] = 1 << i
    table = union_table(5, 2, w)
    for i in bits(31):
        link = [e ^ i for e in w if w[e] == i]
        assert len(link) == 2 and sum(link) == 31-i and not link[0] & link[1]
    print("Five labels with maximum matching size 2. Outputs", len(set(table)))


def old_inputs():
    # All normalized three-label maps at loss one. Larger outputs may have
    # survivors that win on no pair, including ties on a pair.
    for y3, y5, y6, y7 in product((1, 2, 3), (1, 4, 5), (2, 4, 6), range(8)):
        if not (y3 | y5 | y6) & ~y7:
            yield [0, 0, 0, y3, 0, y5, y6, y7]


def packet(h):
    # Old labels 0..2, two dummies, fresh labels 5..13. One packet.
    winners = {}
    for edge in combinations(range(14), 4):
        e = sum(1 << i for i in edge)
        y = h[e & 7]
        tags = {(i-5)//3 for i in edge if i >= 5}
        if len(tags) == 1 and y & (1 << min(tags)):
            winners[e] = 1 << min(tags)
        elif tags:
            winners[e] = min(bits(e & ~31))
        else:
            winners[e] = min(bits(y))
    table = union_table(14, 3, winners)
    for x, y in enumerate(table):
        expected = h[x & 7]
        assert not y & 24 and not (y & 7) & ~expected
        if x >> 5 == 511:
            assert y & 7 == expected
        if y & 7 != expected:
            assert y >> 5 < 511
    assert set(y & 7 for y in table) >= set(h)
    return any(y & 7 != h[x & 7] for x, y in enumerate(table))

def checks():
    # Sufficient large-d estimate at q=ceil(0.7*2^d), using 1/p < 5.
    assert 2*4**3 > 5**3
    for d in (64, 128, 256, 512):
        s = 2**(3*d//4)
        q = (7*2**d+9)//10
        r = Fraction(q-s, 2**d)
        e = sum(r**j/factorial(j) for j in range(7))
        alpha = 1 - 1/e
        assert alpha > Fraction(1, 2)
        assert alpha**d > Fraction(1, 2**d)+Fraction((5*d)**3, s*s)
        print(f"d={d} q=ceil(0.7*2^d). Fixed sets and every label pass.")
    # Rounding bounds used for large t. Valid here for d/t <= 130561.
    assert 3*2*130561 < 2**20 and 3*256*130561 < 34*2**22
    assert (20+22*34)*128 <= 130560
    assert (24*8) < 255 and 24**4 < 2**20
    one = Fraction(1, 128)+Fraction(21, 130560)-1
    two = Fraction(2, 128)+1+Fraction(1, 255)-2+Fraction(1, 8)+Fraction(40, 130560)
    assert max(one, two) < -Fraction(4, 5)
    print("Boundary exponent bounds, one and two witnesses", one, two)


if __name__ == "__main__":
    matched()
    tests = [packet(h) for h in old_inputs()]
    print("One packet on 14 labels. Old maps", len(tests),
          "with some incomplete decoding off full packets", sum(tests))
    assert 8*511**4096 < 512**4096
    print("4096 packets. Exceptional ratio times 8 is strictly below one.")
    checks()
