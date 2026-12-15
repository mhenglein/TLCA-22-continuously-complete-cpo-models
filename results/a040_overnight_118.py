"""Exact comparisons for notes/2026-12-15-a040-118.md. Python 3.12.4.

Run python3 -B results/a040_overnight_118.py with assertions enabled.
All costs are rational, converted to integers with a common denominator.
"""
from fractions import Fraction as F
from functools import cache
from math import lcm
from typing import NamedTuple

from a040_overnight_115 import inner_rows
from a040_overnight_117 import prices, projected, rows, bounds


def nine(m):
    """Charge a four-element exclusive value to a witnessing endpoint."""
    assert 16 <= m <= 19
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    a, b = p/6, c/5
    u = {j: min(d/(9-j), (d-a-(7-j)*b)/2) for j in range(5, 8)}
    U, Z = u[5], u[6]
    q, h = b-a, d/4-U
    assert h >= 0 and 2*h <= b and Z-U >= 7*h
    mx, five, _, several, large = inner_rows(9, p, c, d)
    weak = 23*a+3*q+min(3*U+3*b, 4*U+2*b-a/2)
    assert weak+2*(Z-U)-6*h >= mx
    assert weak+(Z-U)+q-3*h >= mx
    sixth = 6*U+20*a+min(3*a+6*h, 2*a+4*q+6*h, a+5*q+Z-U+3*h,
                          6*q+3*(Z-U)-3*h)
    free = 10*c+15*p+min(5*c+20*p, 6*c+18*p)
    return min(free, projected(m, 8),
               9*min(mx, five-2*h, sixth, several-6*h, large))


@cache
def base(m, r):
    """Projected price before the simultaneous deletion increment."""
    if r == 9 and 16 <= m <= 19:
        return max(projected(m, r), nine(m))
    if r == 12 and 20 <= m <= 22:
        p, c, d = (F(1, m-j) for j in (3, 4, 5))
        free = 10*c+15*p+min(5*c+20*p, 6*c+18*p)
        return max(projected(m, r), min(free, projected(m, 11),
                                        12*min(inner_rows(12, p, c, d))))
    return projected(m, r)


def increment(m, r, x, z):
    p, c = F(1, m-3), F(1, m-4)
    if r != 8:
        return p*x
    g = c-p
    return max((p-g)*max(1, x)+g*z, p+(20 if m <= 23 else 19)*g)


def simple(m, r):
    p, g = F(1, m-3), (F(1, m-4)-F(1, m-3) if r == 8 else 0)
    return 1+2*m + m*min(v-projected(m, r)+base(m, r)+increment(m, r, x, z)
                             -(p-g)*x-g*z for v, _, _, x, z in rows(m, r))


class Label(NamedTuple):
    score: int
    r: int
    e: int
    deficit: int
    zeta: int


def states(m, r, unit, cap):
    """Keep the least score at fixed (r,e,total deficit,zeta)."""
    b = m+1-r
    t = b-2
    p, d = F(1, m-3), F(1, m-5)
    a = prices(m)[0]

    def integer(x):
        assert (x*unit).denominator == 1
        return int(x*unit)

    options = []
    for size in range(2, b+1):
        for q in range(2, size+1):
            cost = (1-(size-q)*d-(q == 2)*p)/q
            assert cost >= a[m+1-size]
            options.append((b-size, b-q, integer(m*cost)))
    start = integer(1+2*m+m*base(m, r))
    cheapest = min(v for _, _, v in options)
    if start+r*cheapest > cap:
        return
    pool = {(0, 0): start}
    for e in range(1, m):
        nxt = {}
        cutoff = cap-max(0, r-e)*cheapest
        for (old_d, old_z), value in pool.items():
            for a0, a1, extra in options:
                k = old_d+a0, old_z+a1
                if value+extra <= cutoff and value+extra < nxt.get(k, cutoff+1):
                    nxt[k] = value+extra
        pool = nxt
        if not pool:
            break
        if e < r:
            continue
        table = [(t+D, integer(m*increment(m, r, x, z)))
                 for D, x, z in bounds(7, r, e, t)]
        for (delta, z), value in pool.items():
            cost = min((v for req, v in table if req <= delta), default=cap+1)
            if value+cost <= cap:
                yield Label(value+cost, r, e, delta, z-t)


def shared(m, unit, root, pool):
    x, r, e, delta, zeta = root
    assert r == e and r in (9, 10)
    total = m*(117*unit-x)
    t = m-1-r
    best = None
    excess = lambda v: max(0, v.score-x)
    # Least price of e above ten, independently on each of the t labels.
    C = {0: 0}
    by_h = {j: min(excess(v) for v in pool if max(0, v.e-10) == j)
            for j in {max(0, v.e-10) for v in pool}}
    for _ in range(t):
        new = {}
        for h, c in C.items():
            for j, add in by_h.items():
                if c+add <= total and c+add < new.get(h+j, total+1):
                    new[h+j] = c+add
        C = new
    for H, other in C.items():
        # Least allowed deficit per private partner for this H.
        req = {}
        for v in pool:
            h = r+v.r-13
            assert h > 0
            j = max(0, t-(zeta+v.zeta+H)//h)
            req[j] = min(excess(v), req.get(j, excess(v)))
        # Over r private partners allow summed requirements up to delta.
        dp = {0: other}
        for _ in range(r):
            nxt = {}
            for i, value in dp.items():
                for j, cost in req.items():
                    if i+j <= delta and (i+j not in nxt or value+cost < nxt[i+j]):
                        nxt[i+j] = value+cost
            dp = nxt
        if dp:
            gap = min(dp.values())-total
            assert gap > 0, (m, root, H, gap, req, total)
            best = gap if best is None else min(best, gap)
    return F(best, unit) if best is not None else None


def main():
    for m in range(10, 34):
        if m >= 27:
            lower = 1+2*m+m*prices(m)[1]
        else:
            lower = min(simple(m, r) for r in range(7, m))
        print(m, 'initial floor', lower)
        if lower > 117:
            continue
        assert 17 <= m <= 20
        unit = lcm(*range(1, m+1))**2
        for r in range(7, m):
            unit = lcm(unit, base(m, r).denominator)
        cap = int(unit*(m*117-(m-1)*lower))
        pool = sorted(v for r in range(7, m) for v in states(m, r, unit, cap))
        assert all(v.score >= unit*lower and v.zeta >= 0 for v in pool)
        roots = [v for v in pool if v.score <= 117*unit]
        print('  labels', len(pool), 'roots', len(roots))
        for r in sorted({v.r for v in roots}):
            gaps = [shared(m, unit, v, pool) for v in roots if v.r == r]
            worst = min((g for g in gaps if g is not None), default='impossible')
            print('  r', r, 'roots', len(gaps), 'least gap', worst)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
