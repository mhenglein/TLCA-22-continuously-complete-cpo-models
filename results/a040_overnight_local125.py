"""Rank seven at budget 124, local comparison. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache
from math import lcm

from a040_overnight_117 import prices
from a040_overnight_119 import extend, rates
from a040_overnight_122 import increment
from a040_overnight_123 import position_cost
from a040_overnight_124 import projected as before, integer
from a040_overnight_core import core
from a040_overnight_heavy9 import price as nine_alternative
from a040_overnight_heavyplus import bounds
from a040_overnight_joint import joint, exact
from a040_overnight_liftprices import frontier as prior
from a040_overnight_repair import small
from a040_overnight_twelve import price as twelve
from a040_overnight_twocut import deficit as twocut
from a040_overnight_unitcut import check as unitcut


@cache
def projected(m, r):
    L = before(m, r)
    if r == 12:
        L = max(L, twelve(m))
    return L


@cache
def clean(r, t):
    return t+unitcut(r, t)


@cache
def frontier(m, r, e, G, d=0):
    p = F(1, m-3)
    t = m-1-r
    cap = e*(t+1)-(m-1+d)
    result = []
    for D, A, N in prior(124, m, r, e, G, d):
        D = max(D, core(m, r, e, G))
        if r == 8 and 14 <= m <= 24:
            D = max(D, joint(m, e, G, d))
            if m <= 16 and e <= 9:
                base, low = ((exact(m, x, d) if e == 8 else small(m, G, x))
                             for x in (False, True))
                D = max(D, base)
                result.append((D, max(A, increment(m, 8, 0, 0)+p), N))
                D = max(D, low)
        if r < e and G < 2*r-e and t >= 5:
            gain = increment(m, 8, 0, 0) if r == 8 else F(0)
            result.append((D, max(A, gain+p), N))
            D = max(D, twocut(m, r))
        if r == 9 and e <= 11 and 16 <= m <= 21:
            if (m, e) == (18, 9):
                result.append((D, max(A, 2*p), N))
                D = max(D, 17)
            result.append((D, max(A, p), N))
            low, high = bounds(m, e, G)
            D = max(D, low)
            if m > 16:
                result.append((D, max(A, nine_alternative(m)-projected(m, 9)), N))
                D = max(D, high)
        elif r == e and 7 <= r <= 14 and 4 <= t <= 17:
            gain = increment(m, 8, 0, 0) if r == 8 else F(0)
            result.append((D, max(A, gain+p), N))
            D = max(D, clean(r, t))
        result.append((D, A, N))
    return tuple(x for x in result if x[0] <= cap)


OUTER = {24: 42, 25: 38, 26: 36,
         27: 33, 28: 32, 29: 30, 30: 28}


def outer(m, r, e):
    theta = F(OUTER.get(m, 0), 1000)
    start = 1+2*m+m*projected(m, r)-theta*(e+1)*(m-1)
    crude = start+m*e*prices(m)[0][r]
    if crude > 125:
        yield crude, r, e, -1, -1
        return
    b = m+1-r
    fees = [[min(position_cost(m, q, s)+theta*rates(m, q, e)[g]
                 for q in range(2, s+1)) for s in range(b, 1, -1)]
            for g in (0, 1)]
    unit = lcm(*(x.denominator for row in fees for x in row))
    low, high = [[integer(x*unit) for x in row] for row in fees]
    for G in range(e if e == r else 0, e+1):
        cases = frontier(m, r, e, G)
        if not cases:
            continue
        charges = [0]
        for j in range(e):
            charges = extend(charges, high if j < G else low)
        for D, increment, N in cases:
            bonus = theta*N*(3-F(2, m-2))
            value = start+m*increment+bonus+F(min(charges[D:]), unit)
            yield value, r, e, G, D


def large(m):
    a, base, general, _ = prices(m)
    if m >= 32:
        return 1+2*m+m*base
    assert m == 31
    values = []
    for r in range(7, m):
        v = general[r]
        if r in (11, 12):
            gain = a[r+1]-a[r]
            assert all(a[j]-a[r] >= (j-r)*gain for j in range(r, m))
            v += (m-1-r)*gain
        values.append(v)
    return 1+2*m+m*min(values)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for m in (10, 11, 12, *range(24, 34)):
        if m >= 31:
            floor = large(m)
            print(m, 'direct floor', floor)
        else:
            floor, r, e, G, D = min(row for r in range(7, m) for e in range(r, m)
                                    for row in outer(m, r, e))
            print(m, 'weight', OUTER.get(m, 0), 'floor', floor, 'r e G D', r, e, G, D)
        assert floor > 124
