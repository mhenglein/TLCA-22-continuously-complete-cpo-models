"""Exact checks for notes/2026-12-15-a040-six122.md. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil, comb

from a040_overnight_117 import count, prices, projected as former, rows
from a040_overnight_120 import projected
from a040_overnight_inner import local as inner, free
from a040_overnight_six121 import prune
from a040_overnight_sixmore import Mark, possible, sixes
from a040_overnight_sixplus import shapes


def unit_counts():
    one = F(1)
    compressed = 48
    for r in (10, 11):
        p = min(free(one, one, one), compressed, inner(r, one, one, one, False))
        compressed = ceil(p)
        assert compressed == {10: 44, 11: 42}[r]
        print('Unit bound at', r, p, 'positions', r+compressed)
    a, low, *_ = prices(10)
    six = 4*a[8]+2*a[7]+F(18, 5)+F(14, 6)+F(18, 7)
    gap = 8*(10*six-101)+2*(10*low-101)
    assert gap == F(8, 3)
    print('Ten labels, eight saturated centres, excess', gap)


def local(m, active):
    for r in range(6 if active else 7, m):
        n = r+50 if active else count(r)+{7: 5, 8: 1, 9: 2, 10: 1, 11: 2}.get(r, 0)
        cap = 91-2*m-n
        assert cap <= min(15, 29-2*m+r)
        if cap == 15:
            assert (m == 10 and active and r == 6 or
                    m in (11, 13) and not active and r == m-1)
        yield from shapes(m, r, active, cap)


def closure_minima():
    """Lower bounds on reciprocal omissions for each family size."""
    tri = list(combinations(range(5), 3))
    best = {}
    for k in range(11):
        pairs = min(len({p for x in triples for p in combinations(x, 2)})
                    for triples in combinations(tri, k))
        for a, single, j in product(range(2), range(6), range(11)):
            n = a+single+j+k
            edges = max(j, pairs)
            v = max(single, next(t for t in range(6) if comb(t, 2) >= edges))
            closure = 1+v+edges+k
            score = 5*a+4*single+3*j+2*k-5+4*(closure-n)
            best[n] = min(score, best.get(n, 1000))
    return [min(best[k] for k in range(n, 27)) for n in range(15, 27)]


def adjusted(m, y, active):
    """Ten times the reciprocal omission charge less the allowance."""
    b = m-y.r-5+y.p
    if m+1-y.r < 5 or (y.b and b < 2+(y.t >= 2)):
        return y.load
    u = y.r-6 if m == 12 and active else y.r-y.t
    return max(-10*y.s, y.load-5*u)


def crossing():
    minima = closure_minima()
    print('Closure minima, K from 15 through 26', *minima)
    for m in range(12, 18):
        K = 2*m-9
        active = [y for y in local(m, True)
                  if m != 12 or y.b == 0 or y.t == 1 and not y.l]
        other = list(local(m, False))
        lam = F(2) if m == 12 else F(11, 20)
        best = max(10*y.s-lam*adjusted(m, y, flag)
                   for flag, pool in [(True, active), (False, other)] for y in pool)
        at_y = min(y.load+10*y.s for y in active if y.r-y.t >= 5)
        bound = (5*best-lam*(at_y+20*(K-6)))/10
        assert bound < minima[K-15]
        print(m, 'reciprocal upper bound', bound, '<', minima[K-15])
        if m == 12:
            continue

        def score(y):
            t = y.load+10*y.s
            u = y.r-y.t
            b = m-y.r-5+y.p
            if m+1-y.r >= 4 and (y.b == 0 or b >= 3+(y.t >= 2)):
                t = max(0, F(2*t-10*u, 3))
            if m == 14:
                assert y.s <= 14
                t -= 20*sum(y.s >= j for j in (7, 11, 13, 14))
            return t-10*y.s

        least = min(score(y) for y in (other if m == 13 else active+other))
        gap = F(6*least, 10)+2*(K-6)+(4*(K-16) if m == 14 else 0)
        assert gap > 0
        print('  nonreciprocal excess', gap)


@cache
def rates(m):
    M = 121-2*m
    a = prices(m)[0]
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    g = c-p
    E = {}
    for r in range(7, m):
        change = projected(m, r)-former(m, r)
        level = min(v for v, *_ in rows(m, r))
        if r == 8:
            bonus = 30 if m == 14 else 31 if 15 <= m <= 19 else 20
            level = min(v-(p-g)*x-g*z+max(p+bonus*g, (p-g)*max(1, x)+g*z)
                        for v, e, D, x, z in rows(m, r))
        E[r] = m*(level+change)-M
    gain = {s: m*(min(F(1, s), 1-p-2*a[m+1-s]-(s-3)*d)-c)/2
            for s in range(3, m-5)}
    assert all(v >= 0 for v in gain.values())
    return M, a, E, m*projected(m, 8)-M, gain


def priced(m):
    M, a, E, H, gain = rates(m)

    @cache
    def incident(r, v, l, b, delta):
        caps = [max(0, m-r-b)]*v+[max(0, m-r-b-1)]*(l-v)+[0]*(r-l)
        if max(caps) > m-1-r or delta > r*(m-1-r):
            return None
        while sum(caps) < delta:
            caps[caps.index(min(caps))] += 1
        return sum(a[r+j] for j in caps)

    @cache
    def price(r, v, l, b, delta, d, public):
        I = incident(r, v, l, b, delta)
        if I is None:
            return None
        if d > 1 and public:
            I += F(1, d)
        else:
            no_extra = incident(r, v, l, b, delta+d-1)
            I += a[r]
            if no_extra is not None:
                I = min(I, no_extra)
        return max(E[r], m*(projected(m, r)+I)-M)

    @cache
    def extra(r, cap):
        return min(gain[s] for s in range(3, min(m+1-r, cap)+1))

    pool = {}
    for y in local(m, False):
        r = y.r
        if y.l and r == m-1:
            continue
        b = m-r-5+y.p
        v = max(0, y.h-3*(y.t-y.l)) if y.t >= 2 else 0
        G = (y.l-v)*extra(r, b+2) if y.l > v else 0
        if v:
            G += v*extra(r, b+1)
        for d in range(2, y.b+1) if y.t >= 2 else (1,):
            Z = m*(F(1, d) if d > 1 else a[max(6, m-b)] if y.t else a[6])
            for public in (True, False) if d >= 3 else (True,):
                B = price(r, v, y.l if d > 1 else 0, b, y.deficit, d, public)
                if B is None:
                    continue
                mark = Mark(r, y.t, y.l, v, y.p, y.h, b, d, public,
                            y.s, y.load, B+G)
                group = pool.setdefault((mark[:-2], Z), [])
                if not any(z.price <= mark.price and z.load <= mark.load for z in group):
                    group[:] = [z for z in group if z.price < mark.price or z.load < mark.load]
                    group.append(mark)
    return [(z, Z) for (_, Z), group in pool.items() for z in group]


def compare(m):
    M, a, E, H, gain = rates(m)
    raw = priced(m)
    for k in (1, m-6):
        base = k*H+(m-6-k)*min(E.values())
        pool = prune([z._replace(price=z.price+k*Z) for z, Z in raw], base)
        print(m, 'factor', k, 'pool', len(raw), 'to', len(pool))
        if not pool:
            continue
        total = left = 0
        for T in sixes(pool, base):
            total += 1
            if not all(possible(T, i) for i in range(6)):
                continue
            left += 1
        assert not left
        print('  six-tuples', total, 'after private requirements', left)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    unit_counts()
    crossing()
    for m in range(10, 23):
        compare(m)
