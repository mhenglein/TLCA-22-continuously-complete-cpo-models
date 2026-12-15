"""Exact checks for notes/2026-12-15-a040-119.md. Python 3.12.4.

Run python3 -B results/a040_overnight_119.py with assertions enabled.
"""
from fractions import Fraction as F
from math import lcm
from functools import cache
from a040_overnight_118 import base, increment
from a040_overnight_117 import prices, inner_rows, bounds


def tournaments(n):
    """Finish all games of each vertex before testing its final outdegree."""
    def build(rows, i, least):
        if i == n:
            yield tuple(rows)
            return
        for mask in range(1 << (n-i-1)):
            wins = mask << (i+1)
            degree = rows[i].bit_count()+wins.bit_count()
            if degree < least:
                continue
            new = rows.copy()
            new[i] |= wins
            for j in range(i+1, n):
                if not wins >> j & 1:
                    new[j] |= 1 << i
            yield from build(new, i+1, degree)
    yield from build([0]*n, 0, 1)


def seven():
    n = case = 0
    best = 100
    for R in tournaments(7):
        if not min(R):
            continue
        n += 1
        good = [J for J in range(128) if 2 <= J.bit_count() <= 4
                and all(w & ~J for i, w in enumerate(R) if J >> i & 1)]
        pairs = sum(J.bit_count() == 2 for J in good)
        if sum(w.bit_count() == 1 for w in R) == 3:
            assert pairs == 18 and len(good) == 53
            case += 1
        else:
            assert pairs >= 19
            best = min(best, len(good))
    assert case and n > case and best >= 60
    print('Tournament checks', n, 'triangle', case, 'other minimum', best)


@cache
def projected(m, r):
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    if r == 7:
        return 19*c+39*p
    if r == 12 and 23 <= m <= 24:
        free = 10*c+15*p+min(5*c+20*p, 6*c+18*p)
        return max(base(m, r), min(free, base(m, 11), 12*min(inner_rows(r, p, c, d))))
    return base(m, r)


# Multiplier in thousandths.
weights = {14: 45, 15: 50, 16: 48, 17: 44, 18: 46, 19: 48, 20: 42,
           21: 40, 22: 35}


@cache
def rates(m, q, e):
    a = F(2, m-2)
    h = F(q-2, q)*max(0, q-7-a*(q-1))
    low, high = (q-1)*(1+a), 2*q+e-3-h
    assert high >= low
    return low, high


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


def extend(row, fees):
    nxt = [None]*(len(row)+len(fees)-1)
    for j, v in enumerate(row):
        for k, f in enumerate(fees):
            if nxt[j+k] is None or v+f < nxt[j+k]:
                nxt[j+k] = v+f
    return nxt


def labels(m, r, e):
    t = m-1-r
    c = F(weights.get(m, 0), 1000)
    start = 1+2*m+m*projected(m, r)-c*(e+1)*(m-1)
    # Every incident has at least the original floor, and every rate is positive.
    crude = start+m*e*prices(m)[0][r]
    if crude > 120:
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
        charges = [0]
        for k in range(e):
            charges = extend(charges, high if k < g else low)
        assert len(charges) == t*e+1
        for D, add in frontier:
            bound = max(D, t+j*gap)
            if bound < len(charges):
                yield start+add+F(min(charges[bound:]), unit), g, bound


def main():
    seven()
    values = []
    for m in range(10, 34):
        if m >= 28:
            floor = 1+2*m+m*prices(m)[1]
            print(m, 'raw', floor)
        else:
            floor, r, e, g, bound = min(
                (v, r, e, g, b)
                for r in range(7, m) for e in range(r, m)
                for v, g, b in labels(m, r, e))
            print(m, 'weight', weights.get(m, 0), 'floor', floor,
                  'at r e good deficit', r, e, g, bound)
        values.append(floor-118)
    print('Least excess', min(values))
    assert min(values) > 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
