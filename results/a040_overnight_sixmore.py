"""Exact controls for notes/2026-12-15-a040-sixmore.md.

Run python3 -B results/a040_overnight_sixmore.py with assertions enabled.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, lcm
from typing import NamedTuple

from a040_overnight_117 import count, prices, projected, rows
from a040_overnight_sixplus import shapes


def raw_rows(m, active):
    M = 119-2*m
    for r in range(6 if active else 7, m):
        A = r+50 if active else count(r)+(r == 8)
        yield from shapes(m, r, active, M-30-A)


@cache
def bounds(m):
    M = 119-2*m
    a, lo, _, _ = prices(m)
    p = F(1, m-3)
    g = F(1, m-4)-p
    E = {r: m*min(rows(m, r))[0]-M for r in range(7, m)}
    E[8] = m*min(v-(p-g)*x-g*z+max(p+20*g, (p-g)*max(x, 1)+g*max(z, 1))
                 for v, e, d, x, z in rows(m, 8))-M
    return M, a, E, m*lo-M, m*projected(m, 8)-M


def reciprocal_minimum():
    """The lower shadow of a family of at least 17 masks on five letters."""
    triples = list(combinations(range(5), 3))
    best = 1000
    shadows = [frozenset(frozenset(a) for k in (1, 2, 3) for a in combinations(x, k))
               for x in triples]
    minima = [min(len(frozenset.union(*q)) for q in combinations(shadows, n))
              for n in (1, 2, 3, 4)]
    assert minima == [7, 11, 13, 14]
    print('Triple shadow minima', *minima)
    for k in range(11):
        for triple_set in combinations(triples, k):
            pairs = len({pair for x in triple_set for pair in combinations(x, 2)})
            for a, l, j in product(range(2), range(6), range(11)):
                n = a+l+j+k
                if n < 17:
                    continue
                edges = max(pairs, j)
                vertices = max(l, next(v for v in range(6) if comb(v, 2) >= edges))
                closure = 1+vertices+edges+k
                best = min(best, 5*a+4*l+3*j+2*k-5+4*(closure-n))
    assert best == 49
    print('Reciprocal lower bound', best)


def f(s):
    assert s <= 13
    return int(s >= 7)+int(s >= 11)+int(s >= 13)


def g(s):
    return max(min(s-v, comb(v, 2)+comb(v, 3)) for v in range(6))


def simple(m, y):
    M, a, E, low, centre = bounds(m)
    j, l = divmod(y.deficit, y.r)
    charge = (y.r-l)*a[y.r+j]+(l*a[y.r+j+1] if l else 0)
    if y.t >= 2 and y.b == 2:
        charge += F(1, 2)
    price = max(E[y.r], m*(projected(m, y.r)+charge)-M)
    z = m*(F(1, y.b) if y.t >= 2 else a[6])
    return price, z


def crossing(m):
    M, a, E, low, centre = bounds(m)
    active = list(raw_rows(m, True))
    pool = active+list(raw_rows(m, False))
    if m == 12:
        assert max(-y.load for y in active) <= 0
        assert max(10*y.s-y.load for y in active) <= 80
        assert max(10*y.s-y.load for y in pool) <= 100
        scores = []
        for y in pool:
            score = 10*y.s-y.load
            if score < 90:
                continue
            price, _ = simple(m, y)
            assert price >= F(score, 10)
            if y.load < 0:
                assert (y.r, y.t, y.l, y.p, y.h, y.b) == (9, 5, 5, 4, 4, 2)
            if not y.load:
                assert score <= 90
            scores.append((score, y.load, price))
        gap = 49+6*low+centre+12*(F(5, 2)+a[6])
        assert gap > 0
        print('12 reciprocal, high rows', len(scores), 'excess', gap)
    if m == 13:
        a1 = max(50*y.s-3*y.load for y in pool)
        a2 = max(-3*y.load for y in active if y.r-y.t >= 5)
        assert 5*a1+a2 < 49*50
        print('13 reciprocal upper bound', F(5*a1+a2, 50))
        # Combine the prices on all common targets.
        targets = {(y.s, y.load, *simple(m, y)) for y in raw_rows(m, False)}
        for k, (lam, eta, tau) in enumerate(((20, 60, 30), (30, 70, 30),
                (40, 80, 30), (50, 100, 30), (60, 110, 30), (68, 131, 27)), 1):
            best = min(v+k*z+F(lam*load, 100)-F(eta*f(s)+tau*g(s), 10)
                       for s, load, v, z in targets)
            gap = 6*best+F(6*eta+26*tau, 10)+k*centre+low+(6-k)*min(E.values())
            assert gap > 0
            print('13 active recipients', k, 'excess', gap)
    if m == 14:
        limit = max(50*f(y.s)-y.load for y in pool)
        assert 6*limit < 50*2*(112-M-16)
        print('14 triple incidences', F(6*limit, 50), '<', 2*(112-M-16))


class Mark(NamedTuple):
    r: int
    t: int
    l: int
    v: int
    p: int
    h: int
    b: int
    d: int
    public: bool
    s: int
    load: int
    price: F

    @property
    def u(self):
        return self.r-self.t


def priced(m, k):
    M, a, E, low, centre = bounds(m)

    @cache
    def incident(r, v, l, b, delta):
        caps = [max(0, m-r-b)]*v+[max(0, m-r-b-1)]*(l-v)+[0]*(r-l)
        if max(caps) > m-1-r or delta > r*(m-1-r):
            return None
        while sum(caps) < delta:
            caps[caps.index(min(caps))] += 1
        return sum(a[r+c] for c in caps)

    @cache
    def price(r, v, l, b, delta, d, public):
        charge = incident(r, v, l, b, delta)
        if charge is None:
            return None
        if d > 1 and public:
            charge += F(1, d)
        else:
            charge += a[r]
            no_extra = incident(r, v, l, b, delta+d-1)
            if no_extra is not None:
                charge = min(charge, no_extra)
        P = max(E[r], m*(projected(m, r)+charge)-M)
        Z = m*(F(1, d) if d > 1 else a[6])
        return P+k*Z

    pool = {}
    for y in raw_rows(m, False):
        b = m-y.r-5+y.p
        v = max(0, y.h-3*(y.t-y.l)) if y.t >= 2 else 0
        for d in range(2, y.b+1) if y.t >= 2 else (1,):
            for public in (True, False) if d >= 3 else (True,):
                cost = price(y.r, v, y.l if d > 1 else 0, b, y.deficit, d, public)
                if cost is None:
                    continue
                row = Mark(y.r, y.t, y.l, v, y.p, y.h, b, d, public, y.s, y.load, cost)
                kept = pool.setdefault(row[:-2], [])
                if not any(z.price <= cost and z.load <= row.load for z in kept):
                    kept[:] = [z for z in kept if z.price < cost or z.load < row.load]
                    kept.append(row)
    return sorted(y for kept in pool.values() for y in kept), k*centre+(m-6-k)*min(E.values())


def filter_once(pool, base, weight):
    while pool:
        best = {}
        scores = []
        for y in pool:
            score = y.price+F(weight*y.load, 10)
            scores.append(score)
            for j in range(y.s+1):
                if j not in best or best[j] > score:
                    best[j] = score
        remaining = []
        for y, score in zip(pool, scores):
            if y.h and y.u not in best or y.p > y.h and y.u-1 not in best:
                continue
            others = ((5-y.p)*best[0] + (y.p-y.h)*best.get(y.u-1, 0)
                      + y.h*best.get(y.u, 0))
            if base+score+others <= 0:
                remaining.append(y)
        if len(remaining) == len(pool):
            break
        pool = remaining
    return pool


def sixes(pool, base):
    """Sorted six-tuples with simultaneous price and omission bounds."""
    weights = (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 18, 22, 30, 50, 100)
    pool = sorted(pool, key=lambda y: y.price+F(4*y.load, 10))
    unit = lcm(10, base.denominator, *(y.price.denominator for y in pool))
    val = [int(y.price*unit) for y in pool]
    step = unit//10
    least = {}
    for i in reversed(range(len(pool))):
        score = tuple(val[i]+w*step*pool[i].load for w in weights)
        least[i] = tuple(map(min, score, least.get(i+1, score)))

    def visit(selected, start, price, load):
        n = 6-len(selected)
        if not n:
            if price <= 0 and load <= 0:
                yield selected
            return
        for i in range(start, len(pool)):
            y = pool[i]
            p = price+val[i]
            z = load+y.load
            if any(p+w*step*z+(n-1)*cost > 0 for w, cost in zip(weights, least[i])):
                continue
            yield from visit(selected+(y,), i, p, z)

    yield from visit((), 0, int(base*unit), 0)


def possible(T, i):
    y = T[i]
    I = set(range(6))
    for P in combinations([j for j in I-{i} if T[j].s >= y.u-1], y.p):
        for S in combinations([j for j in P if T[j].s >= y.u], y.h):
            for V in combinations([j for j in S if T[j].d <= y.b], y.v):
                if y.t >= 2 and sum(not T[j].public for j in (*V, i)) > y.b-2:
                    continue
                for j in S:
                    z = T[j]

                    def room(k):
                        used = y.u if k in S else y.u-1 if k in P else 0
                        return T[k].s-used

                    if sum(room(k) >= z.u-1 for k in I-{j}) < z.p:
                        break
                    avail = [k for k in I-{j} if room(k) >= z.u]
                    if len(avail) < z.h:
                        break
                    if z.t >= 2:
                        free = sum(T[k].public and T[k].d <= z.b for k in avail)
                        if free+z.b-2-(not z.public) < z.v:
                            break
                else:
                    return True
    return False


def compare(m, k):
    pool, base = priced(m, k)
    sizes = [len(pool)]
    for _ in range(2):
        for weight in (0, 4, 6, 2, 5, 7, 8, 10, 12, 16, 20, 26, 32, 50,
                       100, 1, 3, 9, 11, 13, 17, 23, 30, 40):
            pool = filter_once(pool, base, weight)
            if len(pool) < sizes[-1]:
                sizes.append(len(pool))
            if not pool:
                break
    print(m, 'centre factor', k, 'pool sizes', *sizes)
    if not pool:
        return
    total = 0
    remaining = []
    for T in sixes(pool, base):
        total += 1
        if all(possible(T, i) for i in range(6)):
            remaining.append((T, sum(y.price for y in T)+base))
    print('  six-tuples', total, 'after private requirements', len(remaining))
    if remaining:
        assert (m, k) == (14, 1)
        finish(remaining)


def finish(remaining):
    a = prices(14)[0]
    fee = 14*a[7]
    extra = 28*a[8]
    last = []
    for T, gap in remaining:
        assert all(y.r == 9 and 4 <= y.t == y.l <= 5 and 2 <= y.h == y.v
                   and y.p == y.b == 3 and y.d in (2, 3) and y.s <= 5 for y in T)
        assert any(y.t == 5 for y in T)
        if gap+fee > 0:
            continue
        assert all(y.d == 3 for y in T)
        if sum(not y.public for y in T) >= 2:
            continue
        slack = -sum(y.load for y in T)
        assert slack < 30 and gap+extra > 0
        last.append((gap, slack))
    if last:
        print('  final cases', len(last), 'largest slack', F(max(s for g, s in last), 10),
              'least gap with two more members', min(g for g, s in last)+extra)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    reciprocal_minimum()
    for m in (12, 13, 14):
        crossing(m)
    for m in range(10, 21):
        for k in (1, m-6):
            compare(m, k)
