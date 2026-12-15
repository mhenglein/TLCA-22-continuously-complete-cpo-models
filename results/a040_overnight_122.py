"""Exact floors for notes/2026-12-15-a040-122.md. Python 3.12.4."""
from fractions import Fraction as F
from math import lcm
from functools import cache
from a040_overnight_120 import projected as old, increment as prior
from a040_overnight_119 import extend, rates
from a040_overnight_117 import prices, bounds
from a040_overnight_ninecross import ninecross
from a040_overnight_free import gain


@cache
def projected(m, r):
    return max(old(m, r), ninecross(m, r), F(47, m-3) if r == 10 else F(0))


def increment(m, r, x, z):
    v = prior(m, r, x, z)
    if r == 8 and 10 <= m <= 30:
        p = F(1, m-3)
        return max(v, p+gain(m)*p/(m-4))
    return v


# Thousandths. Same pair and deletion comparison as for 120.
weights = {13: 65, 14: 60, 15: 50, 18: 48, 19: 50, 20: 52, 21: 50,
           22: 45, 23: 43, 24: 40, 25: 38, 26: 36, 27: 30, 28: 30, 29: 28}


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
    if crude > 123:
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


SCALE = 1000
UNIT = SCALE*lcm(*range(1, 18))**4
COEFF = {16: (33, 32), 17: (33, 23)}
# (x,y,z,h), each in thousandths. These are witnesses, not hypotheses.
VECTORS = {
    16: [(0, 0, 0, 0), (-336, 0, 548, 0), (0, 511, 224, 0),
         (-185, -523, 358, 397), (-56, 160, 244, 0), (-152, 291, 338, 0),
         (-221, -999, 489, 439), (-111, 128, 255, 0), (-157, 151, 291, 0),
         (0, 206, 233, 81), (-196, 239, 335, 0)],
    17: [(0, 0, 0, 0), (-238, 0, 465, 0), (0, 415, 204, 0),
         (-132, -141, 270, 170), (0, 148, 215, 0), (-168, 282, 334, 0),
         (-64, 115, 218, 0), (0, 184, 211, 72), (-117, 279, 275, 22),
         (-88, 108, 218, 0), (-201, -893, 445, 394)],
}


def scaled(price):
    v = price*UNIT
    assert v.denominator == 1
    return v.numerator


def constants(m):
    t, l = COEFF[m]
    return F(t, 1000), F(l, 1000), F(2, m-2)


@cache
def positions(m, r, e):
    b, H = m+1-r, e+1
    t, l, a = constants(m)
    ans = []
    for q in range(2, b+1):
        for u in range(q):
            g = int(u > 0)
            k = q-1-u
            R = H+2*(q-2)+(u-1)*(e-q+a*(q-1)) if g else (q-1)*(1+a)
            for f in range(2, e if k else 3):
                Z = F(max(0, H-2*f)**2*k, f*(H-f))
                W = k*(g+F(k+1-g, f))-(1-a/2)*u*(u-1)
                for s in {q, b}:
                    P = m*(1-F(s-q, m-5)-F(int(q == 2), m-3))/q
                    v = scaled(P+t*(R+Z)+l*W)
                    small = k if not g and f == 2 else 0
                    ans.append((v, g, u, k, f, b-s, small))
    return ans


@cache
def costs(m, r, e, G, d):
    t, l, a = constants(m)
    b = m+1-r
    start = 1+2*m+m*projected(m, r)-t*(e+1)*(m-1)-l*d*(d+1)
    j = max(0, 2*r-e-G)
    target = 2*(j+1) if e == r+1 and G < r else 0
    levels = [(j, target)]
    if target and j < r-1:
        levels.append((j+1, 0))
    return [(scaled(start+m*increment(m, r, x, z)+n*t*(F(5, 3)-a)),
             b-2+max(D, J*(r-3)), n)
            for D, x, z in bounds(7, r, e, b-2) for J, n in levels]


def certificate(m, r, e, G, d, vec):
    x, y, z, h = [i*(UNIT//SCALE) for i in vec]
    assert z >= 0 and h >= 0
    n = m-1-d
    v = [1000*UNIT, 1000*UNIT]
    for p, g, u, k, f, deficit, small in positions(m, r, e):
        if k <= d and u <= n-G+1:
            assert y % f == 0
            w = p-x*u-y*k//f-z*deficit-h*small
            if w < v[g]:
                v[g] = w
    return (min(p+z*D+h*N for p, D, N in costs(m, r, e, G, d))
            +x*n+y*d+v[0]*(e-G)+v[1]*G)


def profiles(m):
    for r in range(7, m):
        for e in range(r, m):
            for G in range(e, r-1 if e == r else -1, -1):
                for d in range(m-1-G, -1 if G else m-2, -1):
                    best = max(certificate(m, r, e, G, d, v) for v in VECTORS[m])
                    yield F(best, UNIT), r, e, G, d


def main():
    values = []
    for m in range(10, 34):
        if m in COEFF:
            rows = list(profiles(m))
            floor, r, e, G, d = min(rows)
            print(m, 'weights', *COEFF[m], 'profiles', len(rows), 'floor', floor,
                  'at r e G d', r, e, G, d)
        elif m >= 30:
            floor = 1+2*m+m*prices(m)[1]
            print(m, 'raw', floor)
        else:
            floor, r, e, g, bound = min(
                (v, r, e, g, b)
                for r in range(7, m) for e in range(r, m)
                for v, g, b in labels(m, r, e))
            print(m, 'weight', weights.get(m, 0), 'floor', floor,
                  'at r e good deficit', r, e, g, bound)
        assert floor > 121
        values.append(floor-121)
    print('Least excess', min(values))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
