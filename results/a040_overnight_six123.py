"""Checks for notes/2026-12-15-a040-six123.md. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache

from a040_overnight_117 import prices, projected as former, rows
from a040_overnight_120 import projected as previous
from a040_overnight_innerplus import innerplus
from a040_overnight_six121 import prune
from a040_overnight_six122 import adjusted
from a040_overnight_sixmore import Mark, possible, sixes
from a040_overnight_sixplus import shapes


def local(m, active):
    """Rows at marks of a list for 11 <= m <= 23."""
    for r in range(6 if active else 7, m):
        n = r+50 if active else {7: 67, 8: 59, 9: 57, 10: 55, 11: 54,
                                 12: 52, 13: 51, 14: 51}.get(r, 62-r)
        cap = 92-2*m-n
        assert cap <= min(15, 30-2*m+r)
        if cap == 15:
            assert m == 11 and r == 10 and not active
        yield from shapes(m, r, active, cap)


@cache
def projected(m, r):
    return max(previous(m, r), innerplus(m, r))


@cache
def rates(m):
    M = 122-2*m
    a = prices(m)[0]
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    g = c-p
    h = 20 if m < 14 else 30 if m == 14 else 29+F(28, m-5)
    bonus = p+h*g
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
    """At fixed local parameters, retain undominated cost and load pairs."""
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


def cases(raw, m, A):
    """A bounds the number of marks in each incident at the centre."""
    unit = [None, 50, 20, 10, 5, 2, 0]
    for y, Z in raw:
        if y.public:
            yield y, Z
            continue
        j = m+1-y.r
        a = min(A, j-1)
        # Unlisted and additional at the receiving mark.
        if y.s:
            yield y._replace(s=y.s-1, load=y.load+10+unit[a]), Z+F(m, a*j)
        # Unlisted and retained at the receiving mark.
        if not y.u:
            continue
        a = min(a, 6-y.h)
        j = min(j-1, a+y.b-1)
        if y.p == y.h:
            a = min(a, j-2)
        if a > 0:
            load = max(y.load, unit[a]+(y.u-1)*unit[6-y.h]-10*y.s)
            yield y._replace(load=load), Z+F(m, a*j)


def uplift(m, A):
    p, c = F(1, m-3), F(1, m-4)
    if A == 1:
        return m*min(p, 10*(c-p))
    overlap = (0, 0, 11, 4, 1, 0, 0)[A]
    return m*p*max(0, 30-m+(A+1)-overlap)


def small():
    """Ten labels, with or without an active common mark."""
    m = 10
    M, a, E, H, _, _ = rates(m)
    low = m*prices(m)[1]-M
    inactive = min(E.values())
    p, c, d = F(1, 7), F(1, 6), F(1, 5)
    u, t = a[7], a[8]
    good = m*(4*t+2*u+18*d+14*c+18*p)-M
    assert (good, low, inactive) == (F(16, 21), F(-47, 7), F(178, 21))
    assert m*(a[9]-t) == m*(t-u) == 1
    assert 9*good+low > 0 and 7*good+inactive+2*low > 0
    assert 8*good+2*low+18 > 0
    assert 5*(inactive+low) > 0
    print('Ten labels, good, unrestricted, inactive', good, low, inactive)

    top = H+m*(6*d+7*p)
    assert m*(a[9]-d) >= 2
    for q in (2, 3, 4):
        # Two exact pairs and, for q below four, three further small rows.
        lift = 4+3*(q < 4)
        floor = min(top+4, good, low+lift, H+8*m*t,
                    H+m*(8*u+min(2*p, 10*(d-p)))+lift,
                    H+m*(5*u+3*t+p)+max(2, lift-3))
        gap = q*inactive+(m-q)*floor
        assert gap > 0
        print('  inactive count', q, 'active floor', floor, 'excess', gap)


def crossing():
    """A reciprocal edge first. At thirteen restrict the other active marks."""
    for m in range(12, 19):
        K = 2*m-10
        active = [y for y in local(m, True)
                  if m != 12 or not y.b or y.t == 1 and not y.l]
        reciprocal = [y for y in active if y.r-y.t >= 5]
        other = list(local(m, False))
        lam = F(10) if m <= 13 else F(11, 20)
        choices = [(True, reciprocal if m <= 13 else active), (False, other)]
        best = max(10*y.s-lam*adjusted(m, y, flag)
                   for flag, pool in choices for y in pool)
        own = min(y.load+10*y.s for y in reciprocal)
        upper = (5*best-lam*(own+20*(K-6)))/10
        lower = 2*(K-1)+K-11
        assert upper < lower
        print(m, 'reciprocal upper bound', upper, '<', lower)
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
        assert excess > 0
        print('  nonreciprocal excess with at most', n, 'active marks', excess)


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
            n = left = 0
            for T in sixes(pool, base):
                n += 1
                if not all(possible(T, i) for i in range(6)):
                    continue
                left += 1
                if m == 11:
                    assert (A, k) == (1, 5)
                    assert all(y.t == 1 and y.l == 0 for y in T)
                    add = m*min(a[6], 17*(F(1, 7)-F(1, 8))-F(1, 8))
                    gap = base+sum(y.price for y in T)+k*add
                    assert gap == F(869, 336)
                    print('  eleven after further charge', gap)
                    continue
                assert m == 15 and A <= 2
                assert all(y.r == 9 and y.t == y.l == 5 and y.s == 4 and
                           2 <= y.p == y.h == y.v <= 3 and y.d <= 4 for y in T)
                assert sum(y.h == 2 for y in T) <= 2-A
            print('  largest trace', A, 'factor', k, 'pool', len(pool),
                  'six-tuples', n, 'after private requirements', left)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    small()
    crossing()
    for m in range(11, 24):
        compare(m)
