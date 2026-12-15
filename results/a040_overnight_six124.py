"""Checks for notes/2026-12-15-a040-six124.md. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache

from a040_overnight_117 import prices, projected as former, rows
from a040_overnight_120 import projected as previous
from a040_overnight_nineplus import nineplus
from a040_overnight_triples import gain as triples
from a040_overnight_six123 import cases, uplift
from a040_overnight_six121 import prune
from a040_overnight_six122 import adjusted, closure_minima
from a040_overnight_sixmore import Mark, possible, sixes
from a040_overnight_sixplus import shapes


def local(m, active):
    """Rows at marks of a list for 11 <= m <= 23."""
    for r in range(6 if active else 7, m):
        n = r+50 if active else {7: 67, 8: 60, 9: 58, 10: 57, 11: 54,
                                 12: 52, 13: 51, 14: 51}.get(r, 50)
        cap = 93-2*m-n
        assert cap <= min(15, 31-2*m+r)
        if cap == 15:
            assert (active and m == 11 and r == 6 or
                    not active and m in (12, 13) and r == m-1)
        yield from shapes(m, r, active, cap)


@cache
def projected(m, r):
    return max(previous(m, r), nineplus(m, r))


@cache
def rates(m):
    M = 123-2*m
    a = prices(m)[0]
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    g = c-p
    bonus = p+triples(m)*g
    E = {}
    for r in range(7, m):
        change = projected(m, r)-former(m, r)
        level = min(v for v, *_ in rows(m, r))
        if r == 8:
            level = min(v-(p-g)*x-g*z+max(bonus, (p-g)*max(1, x)+g*z)
                        for v, e, D, x, z in rows(m, r))
        E[r] = m*(level+change)-M
    gain = {s: m*(min(F(1, s), 1-p-2*a[m+1-s]-(s-3)*d)-c)/2
            for s in range(3, m-5)}
    assert all(v >= m*(d-c)/2 for v in gain.values())
    assert projected(m, 8) == 15*c+35*p
    return M, a, E, m*projected(m, 8)-M, gain, bonus


def priced(m):
    """Keep the 123 formulas with the new rates and local counts."""
    M, a, E, H, gain, bonus = rates(m)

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
        extra = I+a[r]
        noextra = incident(r, v, l, b, delta+d-1)
        I = extra if noextra is None else min(extra, noextra)
        if d > 1 and public:
            I += F(1, d)
        return max(E[r], m*(projected(m, r)+bonus*(r == 8)+I)-M)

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


def small():
    M, _, E, *_ = rates(10)
    low, inactive = 10*prices(10)[1]-M, min(E.values())
    assert inactive > low and 4*low+6*inactive > 0
    print('Ten labels, universal and inactive excess', low, inactive)
    assert 30+15+58 == M and 29+15+7+56 > M


def reciprocal_small(m, K, active, other):
    """Bound the other active marks by the actual allowance at y."""
    def term(x, flag):
        return adjusted(m, x, flag)+10*x.s

    least_other = min(adjusted(m, x, False) for x in other)
    own = {(10*x.s+x.load, x.s) for x in active}
    adjusted_rows = {(term(x, True), x.s) for x in active}
    gaps = []
    for j in range(27-K):
        at_y = min((v for v, s in own if s >= j), default=None)
        if at_y is None:
            continue
        peer = min(v-10*min(j, s) for v, s in adjusted_rows)
        gaps.append(at_y+10*j+20*(K-6)+5*min(least_other, peer))
    assert min(gaps) > 0
    print(m, 'reciprocal minimum excess', F(min(gaps), 10))


def crossing():
    minima = closure_minima()
    for m in range(12, 19):
        K = 2*m-11
        active = [y for y in local(m, True)
                  if m != 12 or not y.b or y.t == 1 and not y.l]
        reciprocal = [y for y in active if y.r-y.t >= 5]
        other = list(local(m, False))
        if m <= 13:
            reciprocal_small(m, K, reciprocal, other)
        else:
            best = max(200*y.s-11*adjusted(m, y, flag)
                       for flag, pool in [(True, active), (False, other)] for y in pool)
            own = min(y.load+10*y.s for y in reciprocal)
            upper = F(5*best-11*(own+20*(K-6)), 200)
            assert upper < minima[K-15]
            print(m, 'reciprocal upper bound', upper, '<', minima[K-15])
        if m == 12:
            continue

        def score(y):
            T = y.load+10*y.s
            u = y.r-y.t
            b = m-y.r-5+y.p
            if m+1-y.r >= 3 and (not y.b or b >= 2+(y.t >= 2)):
                T = max(0, F(2*T-10*u, 3))
            return T-10*y.s

        left = min(map(score, active))
        right = min(map(score, other))
        n = 0 if m == 13 else 1 if m == 14 else 6
        excess = F((6-n)*right+n*min(right, left), 10)+2*(K-1)
        if m == 15:
            assert excess == 0 and max(y.s for y in active+other if score(y) == left) <= 6
            assert left < right
        else:
            assert excess > 0
        print('  nonreciprocal excess with at most', n, 'active marks', excess)


def last(m, A, k, T, gap):
    """Check the hypotheses of the final arguments in the note."""
    a = rates(m)[1]
    if m == 11:
        assert (A, k) == (1, 5) and all(y.t == 1 and not y.l for y in T)
        extra = m*min(a[7], 17*(F(1, 7)-F(1, 8))-F(1, 8))
        assert gap+k*extra > 0
        return gap+k*extra

    assert m in (14, 15)
    # Bound the outside union by one group of four and two other marks.
    assert any(y.t >= 2 and y.v >= 3 and y.b <= m-11 for y in T)
    outside = sorted((y.d-2 if y.t >= 2 else y.b-1) for y in T)
    assert min(y.t for y in T) >= 1 and m-13+sum(outside[-2:]) < m-7
    if m == 14:
        assert all(y.public for y in T) and k == 1 and gap+m*a[7] > 0
        return gap+m*a[7]

    assert A <= 3 and all(y.s <= 4 for y in T)
    listed = [y for y in T if y.r == 9 and y.t == y.l == 5 and
              2 <= y.p == y.h == y.v <= 3 and y.s == 4]
    assert len(listed) >= 5 and sum(y.h == 3 for y in listed) >= 2
    assert all(y.public or y in listed for y in T)
    assert A == 1 or len(listed) == 6 and sum(y.h == 3 for y in listed) >= 4


def compare(m):
    M, a, E, H, gain, bonus = rates(m)
    raw = priced(m)
    print(m, 'initial pool', len(raw))
    for A in range(1, 7):
        for k in (1, m-6):
            base = k*(H+uplift(m, A))+(m-6-k)*min(E.values())
            pool = prune([z._replace(price=z.price+k*Z)
                          for z, Z in cases(raw, m, A)], base)
            if not pool:
                continue
            n = 0
            kept = []
            for T in sixes(pool, base):
                n += 1
                if all(possible(T, i) for i in range(6)):
                    kept.append(last(m, A, k, T, base+sum(y.price for y in T)))
            print('  largest trace', A, 'factor', k, 'pool', len(pool),
                  'six-tuples', n, 'after private requirements', len(kept))
            if kept and m != 15:
                print('  minimum after further charge', min(kept))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    small()
    crossing()
    for m in range(11, 24):
        compare(m)
