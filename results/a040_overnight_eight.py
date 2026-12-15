"""Finite local checks for notes/2026-12-15-a040-eight.md.
Run python3 -B results/a040_overnight_eight.py with assertions enabled.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check_transversals(sizes):
    colors = tuple(range(5))
    labels = tuple(tuple((j, k) for k in range(size))
                   for j, size in enumerate(sizes))
    full = tuple(product(*labels))
    fixed = {j for j in colors if sizes[j] == 1}
    assert sum(sizes) == 7 and len(fixed) >= 3
    partners = [x for block in labels for x in block]
    pairs = lifts = additions = 0
    for A, T, bad in product(full, full, [None]+partners):
        # x is viable. At most this one other index can fail.
        viable = {j for j in colors if A[j] != bad}
        assert len(viable) >= 4
        pairs += 1
        for omit in colors:
            four = set(colors)-{omit}
            # The two choices on four colors have a common viable anchor.
            anchors = {j for j in four & viable if A[j] == T[j]}
            assert four & fixed & viable <= anchors and anchors
            lifts += 1
            for size in range(4):
                for J in combinations(sorted(four), size):
                    if not viable.intersection(J):
                        assert size <= 1
                        assert viable & (four-set(J))
                        additions += 1
    print('color sizes', sizes, 'choices', pairs, 'four-color comparisons',
          lifts, 'small-set enlargements', additions)


def check_colors_at_y():
    # At y, 0 is the color of x. Test what is forced by the four
    # distinct two-color rows and by equality after replacement.
    rows = {frozenset(s) for n in (1, 2, 3) for s in combinations(range(5), n)}
    assert len(rows) == 25 and sum(0 in s for s in rows) == 11
    accepted = replacements = 0
    for c in product(range(5), repeat=4):
        two = {frozenset([0, j]) for j in c}
        if len(two) < 4 or min(map(len, two)) < 2:
            continue
        accepted += 1
        assert set(c) == set(range(1, 5))
        for j, k in product(c, range(5)):
            if {0, j} == {0, k}:
                assert j == k
                replacements += 1
    print('color orders', accepted, 'invariant replacements', replacements)


def prices():
    assert sum(comb(6, j) for j in (2, 3, 4)) == 50
    assert sum(comb(5, j) for j in (2, 3, 4)) == 25
    assert sum(comb(6, j) for j in range(1, 5)) == 56
    for b in (3, 4):
        for j in range(2, 7):
            assert j <= b+2*max(0, min(5, j)-b)
    assert 15*4+35*3 == 165 and 7*25 == 175
    for m in range(8, 34):
        p, c, d = (F(1, m-j) for j in (3, 4, 5))
        g = c-p
        assert d-c >= g and p >= 4*g
        for L in range(1, 40):
            gain = L*p + max(0, (10-3*L+1)//2)*g
            assert gain >= p+4*g
    print('tree and price comparisons passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    check_transversals((3, 1, 1, 1, 1))
    check_transversals((2, 2, 1, 1, 1))
    check_colors_at_y()
    prices()
