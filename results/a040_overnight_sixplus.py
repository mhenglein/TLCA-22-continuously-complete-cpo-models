"""Exact local comparisons for notes/2026-12-15-a040-sixplus.md.

Run python3 -B results/a040_overnight_sixplus.py with assertions enabled.
The enumerated rows are necessary conditions, not assignments.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement
from typing import NamedTuple

from a040_overnight_117 import count, prices, projected, rows


def multi(n):
    return (1 << n)-n-1


@cache
def antichains():
    """Masks on five marks with possible private counts p and h."""
    masks = [x for x in range(32) if x.bit_count() <= 3]
    result = set()

    def visit(chosen, pool):
        sizes = [x.bit_count() for x in chosen]
        lower = [x.bit_count() for x in masks
                 if any(x != y and x & y == x for y in chosen)]
        degree = [sum(x >> i & 1 for x in chosen) for i in range(5)]
        for h in range(degree.count(1)+1):
            for p in range(h, h+degree.count(0)+1):
                result.add((p, h, *(sizes.count(i) for i in range(4)),
                            *(lower.count(i) for i in range(3))))
        for j, x in enumerate(pool):
            visit(chosen+[x], [y for y in pool[j+1:] if x & y != x])

    visit([], masks)
    return sorted(result)


@cache
def unlisted(u, p, h):
    """Ten times the omission charge, total size and low mask counts."""
    result = set()
    for a in combinations_with_replacement(range(6-h), u):
        if sum(max(0, j-(5-p)) for j in a) > p-h:
            continue
        charge = sum((50, 20, 10, 5, 2, 0)[j] for j in a)
        # Larger charges are treated separately.
        if charge < 200:
            result.add((charge, sum(a), *(a.count(i) for i in range(4))))
    return sorted(result)


def capacity(m, r, p, h, t, l, d):
    """Reserve one part at seven or two at eight if the count permits."""
    q = r+5-m+d
    single = max(0, h-3*(t-l))
    if r == 8 and (t < 3 or single+q <= p):
        return 0
    return max(0, 2*q-p, q-max(0, p-single-1))


class Shape(NamedTuple):
    r: int
    t: int
    l: int
    p: int
    h: int
    b: int
    s: int
    load: int
    deficit: int


def shapes(m, r, active, C):
    """Upper bound s, lower bounds on ten times T-s and on deficit."""
    if C < 0:
        return
    # A single relaxation for T >= 20. Only its s and load bounds,
    # trivial price bounds and absence of outgoing requirements are used.
    yield Shape(r, 0, 0, 0, 0, 0, C, 200-10*C, 0)
    for p, h, a, l, j, k, g0, g1, g2 in antichains():
        t = a+l+j+k
        u = r-t
        b = m-r-5+p
        if u < 0 or b < 1+(t >= 2) or (not u and p > h):
            continue
        if active and m == 12 and u < 5:
            continue
        if not active and r <= 8:
            while b >= 1+(t >= 2) and capacity(m, r, p, h, t, l, b) >= r-6:
                b -= 1
            if b < 1+(t >= 2):
                continue
        for charge, total, n0, n1, n2, n3 in unlisted(u, p, h):
            x = n0+a
            w0 = int(not a and n0 < 2)
            w1 = 6-a-l-(n1+multi(x) if x else n1//2)
            w = max(g2+max(w1, g1+max(g0, w0)),
                    16-a-l-j-n2-multi(x+n1+l),
                    26-t-n3-multi(x+n1+l+n2+j))
            if w > C:
                continue
            delta = r*(5-p)+p-total-l-2*j-3*k
            yield Shape(r, t, l, p, h, b, C-w, charge-10*(C-w), max(0, delta))


def crossing(m, M):
    if m <= 11 or m >= 16:
        return
    vals = []
    for r in range(6, m):
        for active in (False, True):
            if r == 6 and not active:
                continue
            C = M-30-(r+50 if active else count(r))
            for y in shapes(m, r, active, C):
                vals.append((y.s, y.load, active))
    if m == 12:
        a = max(10*s-z for s, z, _ in vals)
        b = max(-z for s, z, active in vals if active)
        assert 5*a+b < 410
        print(m, 'reciprocal bounds', F(a, 10), F(b, 10), 'sum', F(5*a+b, 10))
    else:
        def triples(s):
            assert s <= 12
            return int(s >= 7)+int(s >= 11)
        limit = max(50*triples(s)-z for s, z, _ in vals)
        need = 2*(112-M-16)
        assert 6*limit < 50*need
        print(m, 'triple incidences', F(6*limit, 50), '<', need)


class Mark(NamedTuple):
    r: int
    t: int
    l: int
    p: int
    h: int
    b: int
    s: int
    load: int
    cost: F

    @property
    def u(self):
        return self.r-self.t


def filter_once(pool, base, weight):
    """Use one weighted total and the private requirements until stable."""
    while pool:
        best = {}
        scores = {}
        for y in pool:
            scores[y] = y.cost+F(weight*y.load, 10)
            for j in range(y.s+1):
                if j not in best or best[j] > scores[y]:
                    best[j] = scores[y]
        remaining = []
        for y, score in scores.items():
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


def finish(pool, base, M):
    """Terminal six-tuples, with all mark parameters retained."""
    good = (9, 5, 5, 3, 3, 3, 4)
    low = (9, 5, 5, 2, 2, 2, 4)
    cases = set()
    for six in combinations_with_replacement(pool, 6):
        if sum(y.load for y in six) > 0:
            continue
        gap = base+sum(y.cost for y in six)
        if gap > 0:
            continue
        if any(sum(z.s >= y.u for z in six)-(y.s >= y.u) < y.h or
               sum(z.s >= y.u-1 for z in six)-(y.s >= y.u-1) < y.p for y in six):
            continue
        g = sum(y[:7] == good for y in six)
        b = sum(y[:7] == low for y in six)
        assert g >= 4 and b <= 1
        assert all(y.s <= 1 and y.r == 8 or y[:7] in (good, low) for y in six)
        cases.add((g, b, 6-g-b, gap))
    assert cases
    for g, b, e, gap in sorted(cases):
        print('  G, B, eights, lower excess', g, b, e, gap)
        if e:
            continue  # Two disjoint triples already require six nines.
        paid = 14*(projected(14, 9)+F(3, 4)+F(2, 5)+F(4, 6)+F(1, 3))-M
        assert paid == F(9, 2)
        assert all(y.cost <= F(3, 10)+F(14, 3) for y in pool if y[:7] == good)
        final = gap+(4-b)*(paid-F(3, 10))
        assert final > 0
        print('    with public marks', final)


def compare(m):
    M = 118-2*m
    crossing(m, M)
    a = prices(m)[0]
    E = {r: m*min(rows(m, r))[0]-M for r in range(7, m)}
    O = min(E.values())
    centre = m*projected(m, 8)-M
    effects = {}

    @cache
    def price(r, delta, exact):
        j, l = divmod(delta, r)
        assert j+(l > 0) <= m-1-r
        charge = (r-l)*a[r+j]+(l*a[r+j+1] if l else 0)
        if exact:
            charge += F(1, 2)
        return max(E[r], m*(projected(m, r)+charge)-M)

    for r in E:
        C = M-30-count(r)
        for y in shapes(m, r, False, C):
            v = price(r, y.deficit, y.t >= 2 and y.b == 2)
            z = m*(F(1, y.b) if y.t >= 2 else a[6])
            key = tuple(y[:8])
            if key not in effects or v < effects[key][0]:
                effects[key] = (v, z)

    for k in (1, m-6):
        base = k*centre+(m-6-k)*O
        pool = sorted(Mark(*key, v+k*z) for key, (v, z) in effects.items())
        sizes = [len(pool)]
        for weight in (0, 4, 5, 6, 8, 10, 12, 13, 15, 18, 20, 22, 25, 30, 50, 80):
            pool = filter_once(pool, base, weight)
            if len(pool) < sizes[-1]:
                sizes.append(len(pool))
            if not pool:
                break
        print(m, 'centre factor', k, 'pool sizes', *sizes)
        if m == 14 and k == 1:
            finish(pool, base, M)
        else:
            assert not pool


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    print('Antichain summaries', len(antichains()))
    shadows = [frozenset(frozenset(a) for k in (1, 2, 3) for a in combinations(x, k))
               for x in combinations(range(5), 3)]
    minima = [min(len(frozenset.union(*q)) for q in combinations(shadows, n))
              for n in (1, 2, 3)]
    assert minima == [7, 11, 13]
    print('Triple shadow minima', *minima)
    for m in range(10, 20):
        compare(m)
