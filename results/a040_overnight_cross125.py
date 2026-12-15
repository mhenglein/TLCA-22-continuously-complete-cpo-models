"""Crossings at budget 125. Python 3.12.4."""
from fractions import Fraction as F
from itertools import combinations_with_replacement

from a040_overnight_outer126 import LIFTS
from a040_overnight_six122 import adjusted
from a040_overnight_sixplus import shapes


def charge(K):
    """Five singleton contributions at a reciprocal mark, in tenths."""
    best = 250
    for sizes in combinations_with_replacement(range(1, 7), 5):
        degrees = [(0, 26, 11, 4, 1, 0, 0)[a] for a in sizes]
        if sum(degrees) < K-1+max(0, K-6)+max(0, K-16):
            continue
        best = min(best, sum((0, 50, 20, 10, 5, 2, 0)[a] for a in sizes))
    return best


def local(m, active):
    for r in range(6 if active else 7, m):
        N = r+(50 if active else LIFTS.get(r, max(0, 62-2*r)))
        C = 94-2*m-N
        assert C <= 15
        if C == 15:
            assert m in (13, 14) and r == m-1
        yield from shapes(m, r, active, C)


def nonreciprocal(m, y):
    T = y.load+10*y.s
    u = y.r-y.t
    b = m-y.r-5+y.p
    if m+1-y.r >= 3 and (not y.b or b >= 2+(y.t >= 2)):
        T = max(0, F(2*T-10*u, 3))
    return T-10*y.s


def check(m):
    K = 2*m-12
    a = [y for y in local(m, True)
         if m != 12 or not y.b or y.t == 1 and not y.l]
    b = list(local(m, False))
    own = [y for y in a if y.r-y.t >= 5]
    floor = min(adjusted(m, y, False) for y in b)
    print('m', m, 'K', K, 'singleton charge', F(charge(K), 10))
    limit = 0
    if m > 12:
        left = min(nonreciprocal(m, y) for y in a)
        right = min(nonreciprocal(m, y) for y in b)
        gap = 6*min(left, right)+20*(K-1)
        print('  nonreciprocal', F(left, 10), F(right, 10), 'gap', F(gap, 10))
        if gap <= 0:
            limit = -gap//20
            assert m == 15 and limit == 4

    gaps = []
    for j in range(27-K):
        feasible = [y for y in own if y.s >= j]
        if not feasible:
            continue
        T = max(charge(K+j), min(y.load+10*y.s for y in feasible))
        peer = min(adjusted(m, y, True)+10*max(0, y.s-max(limit, j)) for y in a)
        gaps.append(T+10*j+20*(K-6)+5*min(peer, floor))
    print('  reciprocal gap', F(min(gaps), 10))
    assert min(gaps) > 0
    if limit:
        gap = 6*min(-10*limit, right)+20*(K-1)
        print('  final nonreciprocal gap', F(gap, 10))
        assert gap > 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    for m in [12, *range(15, 20)]:
        check(m)
