"""Exact floors for notes/2026-12-15-a040-121.md. Python 3.12.4."""
from fractions import Fraction as F
from math import lcm
from functools import cache
from a040_overnight_120 import projected as old, increment as prior
from a040_overnight_119 import extend, rates
from a040_overnight_117 import prices, bounds
from a040_overnight_ten import ten
from a040_overnight_triples import gain


@cache
def projected(m, r):
    return max(old(m, r), ten(m, r))


def increment(m, r, x, z):
    v = prior(m, r, x, z)
    if r == 8 and 14 <= m <= 22:
        p = F(1, m-3)
        return max(v, p+gain(m)*p/(m-4))
    return v


# Thousandths. Same pair and deletion comparison as for 120.
weights = {13: 65, 14: 60, 15: 50, 16: 55, 17: 52, 18: 48, 19: 48,
           20: 46, 21: 46, 22: 45, 23: 43, 24: 40, 25: 38, 26: 36, 27: 30, 28: 30}


@cache
def options(m, r, e):
    b = m+1-r
    p, d = F(1, m-3), F(1, m-5)
    c = F(weights.get(m, 0), 1000)
    table = [[], []]
    for s in range(b, 1, -1):
        for flag in (0, 1):
            table[flag].append(min(
                m*(1-(s-q)*d-(q == 2)*p)/q+c*rates(m, q, e)[flag]
                for q in range(2, s+1)))
    return table


def labels(m, r, e):
    t = m-1-r
    c = F(weights.get(m, 0), 1000)
    start = 1+2*m+m*projected(m, r)-c*(e+1)*(m-1)
    # Every incident has at least the original floor, and every rate is positive.
    crude = start+m*e*prices(m)[0][r]
    if crude > 122:
        yield crude, -1, -1
        return
    low, high = options(m, r, e)
    gap = r-3
    unit = lcm(*(x.denominator for x in low+high))
    low = [int(unit*v) for v in low]
    high = [int(unit*v) for v in high]
    frontier = [(t+D, m*increment(m, r, x, z))
                for D, x, z in bounds(7, r, e, t)]
    seen = set()
    for j in range(1 if e == r else t*(e-1)//gap+1):
        g = max(0, r-(e-r)-j)
        if g in seen:
            break
        seen.add(g)
        cases = [(g, 0)]
        if e == r+1:
            bonus = 2*c*(1+j)*(3-F(2, m-2))
            cases = [(g, bonus), (g+1, 0)]
        for good, bonus in cases:
            charges = [0]
            for k in range(e):
                charges = extend(charges, high if k < good else low)
            assert len(charges) == t*e+1
            for D, add in frontier:
                bound = max(D, t+j*gap)
                if bound < len(charges):
                    yield start+bonus+add+F(min(charges[bound:]), unit), good, bound


def main():
    values = []
    for m in range(10, 34):
        if m >= 29:
            floor = 1+2*m+m*prices(m)[1]
            print(m, 'raw', floor)
        else:
            floor, r, e, g, bound = min(
                (v, r, e, g, b)
                for r in range(7, m) for e in range(r, m)
                for v, g, b in labels(m, r, e))
            print(m, 'weight', weights.get(m, 0), 'floor', floor,
                  'at r e good deficit', r, e, g, bound)
        values.append(floor-120)
    print('Least excess', min(values))
    assert min(values) > 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
