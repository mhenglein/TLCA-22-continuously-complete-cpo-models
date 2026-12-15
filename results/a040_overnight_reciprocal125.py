"""Restricted reciprocal comparison on 13 and 14 labels at budget 125."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

from a040_overnight_cross125 import local, adjusted, nonreciprocal


def charge(K):
    need = [sum(max(0, K-sum(comb(t, j)*comb(5-t, l)
                             for l in range(k) for j in range(4-l)))
                for k in (1, 2, 3)) for t in range(5)]
    best = 250
    for sizes in combinations_with_replacement(range(1, 7), 5):
        degrees = [(0, 26, 11, 4, 1, 0, 0)[a] for a in sizes]
        if all(sum(degrees[t:]) >= need[t] for t in range(5)):
            best = min(best, sum((0, 50, 20, 10, 5, 2, 0)[a] for a in sizes))
    return best


def check(m):
    K = 2*m-12
    a = list(local(m, True))
    b = list(local(m, False))
    raw = min(nonreciprocal(m, y) for y in a+b)
    print(m, "unrestricted nonreciprocal gap", F(6*raw+20*(K-1), 10))
    a = [y for y in a if y.r-y.t >= 5]
    floor = min(adjusted(m, y, False) for y in b)
    gaps = []
    for j in range(27-K):
        feasible = [y for y in a if y.s >= j]
        if not feasible:
            continue
        T = max(charge(K+j), min(y.load+10*y.s for y in feasible))
        peer = min(adjusted(m, y, True)+10*max(0, y.s-j) for y in a)
        gaps.append(T+10*j+20*(K-6)+5*min(peer, floor))
    print(m, "singleton charge", F(charge(K), 10), "reciprocal only", F(min(gaps), 10))
    if m == 14:
        assert min(gaps) > 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    check(13)
    check(14)
