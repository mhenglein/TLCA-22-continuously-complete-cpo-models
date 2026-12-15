"""Rank-seven repair and one-extra comparison, Python 3.12.4."""
from functools import cache
from itertools import product
from math import comb

from a040_overnight_delete import partitions, pressure
from a040_overnight_joint import bound
from a040_overnight_triangledelete import triangle_pressure


@cache
def small(m, G, clean):
    """Budget 124, r=8, e=9, G an upper bound, clean for X=0."""
    assert 14 <= m <= 16 and 0 <= G <= 9
    t = m-9
    for D in range(t, t+26):
        for y in range(max(0, 8-G), 8):
            h = comb(y, 2)
            excess = D-t-8*h-1+y*y
            if excess < 0 or h > t:
                continue
            for s in partitions(t-h+excess, t-h, 8):
                p = (triangle_pressure(8, t, s) if y == 2 else
                     pressure(7, 9, s) if y <= 1 else (0, 0))
                if p is None or clean and p[0]:
                    continue
                if clean and s.count(1):
                    q = t-h-s.count(1)+max(1, y)
                    if comb(q, 5) < 2*s.count(1):
                        continue
                base = (6,)*h+tuple(i for i in s if i <= 5)
                large = [tuple(x for x in (i, i-1) if x <= 7) for i in s if i >= 6]
                for other in product(*large):
                    seq = tuple(sorted(base+other, reverse=True))
                    if bound(m, 9, seq, G) <= D:
                        return D
    return t+26


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print('m, G, Delta at r=8 e=9, unrestricted and X=0')
    for m in (14, 15, 16):
        for G in range(4, 10):
            print(m, G, small(m, G, False), small(m, G, True))
    assert small(15, 7, True) >= 18
