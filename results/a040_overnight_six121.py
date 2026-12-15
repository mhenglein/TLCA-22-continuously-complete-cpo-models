"""Exact comparisons for notes/2026-12-15-a040-six121.md.

Run python3 -B results/a040_overnight_six121.py with assertions enabled.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, lcm

from a040_overnight_117 import count, prices, projected as former, rows
from a040_overnight_119 import projected
from a040_overnight_sixmore import Mark, f, possible, sixes
from a040_overnight_sixplus import shapes


def local(m, active):
    for r in range(6 if active else 7, m):
        n = r+50 if active else count(r)+{7: 3, 8: 1, 9: 1}.get(r, 0)
        cap = 90-2*m-n
        assert cap <= min(15, 28-2*m+r)
        if cap == 15:
            assert not active and m in (11, 12) and r == m-1
        yield from shapes(m, r, active, cap)


def closure_minima():
    """Reciprocal downward-closure bound of sixmore, for each family size."""
    tri = list(combinations(range(5), 3))
    best = {}
    for k in range(11):
        pairs = min(len({p for x in triples for p in combinations(x, 2)})
                    for triples in combinations(tri, k))
        for a, single, j in product(range(2), range(6), range(11)):
            n = a+single+j+k
            edges = max(j, pairs)
            v = max(single, next(t for t in range(6) if comb(t, 2) >= edges))
            score = 5*a+4*single+3*j+2*k-5+4*(1+v+edges+k-n)
            best[n] = min(score, best.get(n, 1000))
    return [min(best[k] for k in range(n, 27)) for n in range(16, 27)]


def crossing():
    minima = closure_minima()
    print('Closure minima, K from 16 through 26', *minima)
    for m in range(12, 18):
        K = 2*m-8
        active = list(local(m, True))
        other = list(local(m, False))
        whole = active+other
        lam = F(2) if m == 12 else F(3, 5)
        best = max(10*y.s-lam*y.load for y in whole)
        at_y = min(y.load+5*(K-6+y.s) for y in active if y.r-y.t >= 5)
        bound = (5*best-lam*at_y)/10
        assert bound < minima[K-16]
        print(m, 'reciprocal upper bound', bound, '<', minima[K-16])
        if m == 12:
            continue

        def score(y):
            t = y.load+10*y.s
            u = y.r-y.t
            b = m-y.r-5+y.p
            if m+1-y.r >= 4 and (y.b == 0 or b >= 3+(y.t >= 2)):
                t = max(0, F(2*t-10*u, 3))
            return t-10*y.s-(20*f(y.s) if m == 14 else 0)

        least = min(score(y) for y in (other if m == 13 else whole))
        gap = F(6*least, 10)+2*(K-6)+(4*(K-16) if m == 14 else 0)
        assert gap > 0
        print('  nonreciprocal excess', gap)


@cache
def rates(m):
    M = 120-2*m
    a = prices(m)[0]
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    g = c-p
    E = {}
    for r in range(7, m):
        change = projected(m, r)-former(m, r)
        level = min(v for v, *_ in rows(m, r))
        if r == 8:
            level = min(v-(p-g)*x-g*z+max(p+20*g, (p-g)*max(1, x)+g*z)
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


def prune(pool, base):
    """The sixmore filter using a common integer denominator."""
    unit = lcm(10, base.denominator, *(y.price.denominator for y in pool))
    first = int(base*unit)
    pool = [(y, int(y.price*unit)) for y in pool]
    for _ in range(2):
        for weight in (0, 4, 6, 2, 5, 7, 8, 10, 12, 16, 20, 26, 32, 50,
                       100, 1, 3, 9, 11, 13, 17, 23, 30, 40):
            while pool:
                best = {}
                values = []
                for y, cost in pool:
                    v = cost+weight*(unit//10)*y.load
                    values.append(v)
                    for j in range(y.s+1):
                        best[j] = min(best.get(j, v), v)
                keep = []
                for (y, cost), score in zip(pool, values):
                    if y.h and y.u not in best or y.p > y.h and y.u-1 not in best:
                        continue
                    others = ((5-y.p)*best[0]+(y.p-y.h)*best.get(y.u-1, 0)
                              +y.h*best.get(y.u, 0))
                    if first+score+others <= 0:
                        keep.append((y, cost))
                if len(keep) == len(pool):
                    break
                pool = keep
    return sorted(y for y, cost in pool)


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
            assert m == 18 and k == 1 and all(y.d == 3 for y in T)
            gap = base+sum(y.price for y in T)+m*a[7]
            assert gap > 0
            print('  excess with one further incident', gap)
        print('  six-tuples', total, 'after private requirements', left)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    crossing()
    for m in range(10, 22):
        compare(m)
