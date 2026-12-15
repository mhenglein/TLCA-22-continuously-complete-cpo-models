"""Exact finite comparisons for notes/2026-12-15-a040-114.md.

Run python3 -B results/a040_overnight_114.py with assertions enabled.
Only the standard library and the C028 prices from the 112 note are used.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from typing import NamedTuple

from a040_overnight_seven import inner, prices, used


class Row(NamedTuple):
    r: int
    witness: bool  # Some other label is omitted by at least 30 middle values.
    exact: bool    # e = r.
    through: int   # Lower bound on the number of used positions.
    base: F        # Price before the incident improvement.


def delta(a, r):
    return a[r+1]-a[r] if r+1 in a else F(0)


def first(m):
    """Exclude a six-cover or a seven-cover with a sink."""
    M = 112-2*m
    a, low, general, nonfree = prices(m)
    u, t = a[7], a[8]
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    T = 15*c+35*p
    # Each pair gives (row cost, largest allowance for one incident value).
    # These are the small-cover rows of C028 with the common 8u bound.
    exchange = 18*(d-c)+17*(c-p)
    six = 4*t+2*u+18*d+14*c+18*p
    zero = 7*u+T+exchange
    one = 7*u+T+p+9*(d-p)
    small = [(6*d+T+7*p, d), (six, t), (7*u+T+3*c, u),
             (zero, u), (one, u), (7*u+T+min(2*p+8*(d-c), 3*p), u),
             (8*u+T+min(2*p, 10*(d-p)), u), (5*u+3*t+T+p, t)]
    assert low == min(min(w for w, _ in small), *general.values())
    add = {r: min(a[r], (m-r-1)*delta(a, r)) for r in range(8, m)}
    heavy = [r for r in range(6, m) if used(r) <= M-30]
    assert min(used(r) for r in range(6, m)) > M-45
    assert all(delta(a, r) >= delta(a, r-1) > 0 for r in range(8, m-1))

    if m >= 16:
        assert all(r >= 12 for r in heavy)
        if not heavy:
            print(m, 'no heavy label')
            return
        margin = 6*min(general[r]+add[r] for r in heavy)+(m-6)*low-M
        assert margin > 0
        print(m, 'six heavy', margin)
        return

    if m == 12:
        assert M-30 == 58
        high = min(general[r]+add[r] for r in range(8, m))
        expensive = min(high, zero, six, 8*u+T+exchange,
                        one+3*(t-u), one+a[m-1]-u)
        assert expensive >= one
        margins = (6*high+6*low-M, 6*(expensive+one)-M)
        assert min(margins) > 0
        print(m, 'six high / twelve heavy', *margins)
        return

    # m = 13,14,15. A free five-set is too costly in positions at a
    # heavy label with r in 8..11. At 13, six colours also need checking.
    assert 8+49 > M-30
    G = {r: nonfree[r]+add[r] for r in range(8, m)}
    if m == 13:
        assert M-30 == 56
        high = min(G.values())
        tiny = six+a[m-2]-t  # size at most 3
        assert high >= tiny >= six
        margins = (6*(high+six)+low-M, 12*tiny+low-M)
        assert min(margins) > 0
        print(m, 'twelve heavy, at least six high / fewer', *margins)
    else:
        assert all(r >= m-5 for r in heavy)
    assert min(r for r in heavy if r >= 8) == m-5
    assert used(m-5) == M-30
    # At least one mark has r >= m-4. Every other label has a pair to it.
    peak = a[m-4]
    ambient = min([w+max(0, peak-v) for w, v in small]
                  + [general[r]+max(add[r], peak-a[r]) for r in range(8, m)])
    high = min(G[r] for r in range(m-4, m))
    margins = []
    for z in range(6):
        source = ambient
        if z >= 2:
            forced = a[m+1-(8-z)]
            source = max(source, min(w+z*max(0, forced-v) for w, v in small))
        margins.append(z*G[m-5]+(6-z)*high+(m-7)*ambient+source-M)
    assert min(margins) > 0
    print(m, 'z = 0..5', *margins)


def refined(r, p, c, d):
    """Middle contribution from Q with no free five-set and trivial
    intersections of the incident values at every index.
    """
    alpha, gamma = p/(r-3), c/(r-4)
    u = {j: min(d/(r-j), (d-alpha-(r-j-2)*gamma)/2)
         for j in range(5, r-1)}
    U, Z = u[5], u[6]
    eps = min([U-gamma]+[u[j+1]-u[j] for j in range(5, r-2)])
    q = gamma-alpha
    assert eps >= 0 and q >= 0
    assert gamma-alpha/2 == min(c/(r-4), (c-alpha-(r-6)*gamma)/2)
    assert all((r-j)*price <= d and 2*price+alpha+(r-j-2)*gamma <= d
               for j, price in u.items())
    # Maximum pair, with or without an exclusive maximum.
    ordinary = 3*U+3*gamma+(r-7)*min(eps, q)
    exclusive = 4*U+2*gamma-alpha/2+(r-7)*eps
    maximum = 23*alpha+min(ordinary, exclusive)
    five = 2*U+3*Z+10*alpha+10*min(gamma, 2*alpha)
    six = 6*U+20*alpha+min(2*alpha+min(alpha, 3*q),
                           alpha+5*q, 6*q+3*(Z-U))
    small = 7*U+20*alpha+min(alpha, 6*q)
    large = min(7*Z+18*alpha, 8*Z+16*alpha)
    bound = r*min(maximum, five, six, small, large)
    assert bound >= inner(r, p, c, d)
    return bound


def initial(m):
    """Return all remaining label types with their scaled excesses."""
    a, _, general, _ = prices(m)
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    M = 112-2*m
    table = {}
    for r in range(7, m):
        if r == 7:
            choices = [(False, 60, general[7])]
        elif r >= 12:
            choices = [(False, used(r), general[r])]
        else:
            free = 10*c+15*p+(min(5*c+20*p, 6*c+20*p, 7*d+17*p)
                              if r == 8 else min(5*c+20*p, 6*c+18*p))
            # At eight, a sink after compression gives the same witness.
            if r == 8:
                assert free <= 15*c+35*p
            compressed = general[r-1]-(r-1)*a[r-1]
            rest = min(compressed, refined(r, p, c, d))
            choices = [(True, r+49, r*a[r]+free),
                       (False, used(r), r*a[r]+rest)]
        for witness, through, base in choices:
            b = m+1-r
            change = delta(a, r)
            exact = Row(r, witness, True, through, base)
            table[exact] = m*(base+(b-2)*change)-M
            if r < m-1:
                other = Row(r, witness, False, through+1, base)
                inc = min(2*a[r], a[r]+min(b-2, r-2)*change)
                table[other] = m*(base+inc)-M
    return a, table


def pair_gain(r, x, neighbour):
    """Fractional charge for the distinct pair outputs from this y."""
    j = x+r-neighbour.r
    assert j >= 0
    if j == 0 or (neighbour.exact and neighbour.r >= r):
        return F(max(0, r-1-j)*max(0, r-2-j), j+2)
    return F(0)


def tighten(m, a, table, targets):
    """One simultaneous pass. For each designated row force D >= target."""
    M = 112-2*m
    lam = F(4, 3)
    mu = F(7, 8) if m == 14 else F(3, 2)
    best = min(table.values())
    changed = dict(table)
    for r, target in targets.items():
        row, = [row for row in table if row.r == r and table[row] <= 0]
        assert row.exact and (r == 7 or (r == 8 and row.witness))
        b = m+1-r
        S = b-2+target-1
        loss = (0, 1, 4, 11)[target-1]
        lift = 18*4+35*2 if r == 7 else 2*49+15+35
        cap = r*M-r*(r-1)-lift+loss
        # Minimize one price at y over a superset of all choices.
        lower = min(cost + mu*x + lam*(other.through+pair_gain(r, x, other))
                    for x in range(b-1) for other, cost in table.items()
                    if other.r <= r+x)
        gap = table[row]+(m-r-1)*best+r*lower-mu*S-lam*cap
        assert gap > 0
        # D >= target. Balance the integer deficits by convexity.
        h, k = divmod(b-2+target, r)
        assert h+(k > 0) <= b-2
        extra = (r-k)*a[r+h]+(k*a[r+h+1] if k else 0)-r*a[r]
        new = m*(row.base+extra)-M
        assert new > table[row]
        changed[row] = new
        print('  r', r, 'D >=', target, 'gap', gap, 'excess', table[row], '->', new)
    return changed


def second(m):
    a, table = initial(m)
    low = min(table.values())
    positive = min(value for value in table.values() if value > 0)
    print(m, 'initial minimum', low, 'least positive', positive)
    for row, value in table.items():
        if value <= 0:
            assert row.exact and (row.r == 7 or (row.r == 8 and row.witness))
    if 13 <= m <= 16:
        goals = {13: {7: 1}, 14: {7: 2, 8: 2}, 15: {7: 3, 8: 3},
                 16: {7: 2, 8: 4}}
        table = tighten(m, a, table, goals[m])
        if m == 15:
            table = tighten(m, a, table, {8: 4})
    low = min(table.values())
    if low <= 0:
        source, = [row for row, value in table.items() if value <= 0]
        assert source.r == 8 and source.witness
        other = min(cost for row, cost in table.items() if row.through <= 112-2*m-30)
        gap = other+(m-1)*low
        assert gap > 0
        print('  heavy witness', other, 'gap', gap)
    else:
        print('  all excesses positive', low)


def six_colour_controls():
    """Direct checks of the two small combinatorial assertions in the l=6 row."""
    # On five nonsink colours, a changed pair can itself use an extra
    # of that support or extend to both four-supersets of a triple.
    # Enumerate all possible traces of the two extras, allowing equality.
    P = range(5)
    sets = [frozenset(J) for j in range(5) for J in combinations(P, j)]
    pairs = [s for s in sets if len(s) == 2]
    triples = [s for s in sets if len(s) == 3]
    four = [s for s in sets if len(s) == 4]
    changed = 0
    for a in sets:
        for b in sets:
            extra = {a, b}
            possible = set(pairs) & extra
            for t in triples:
                if all(s in extra for s in four if t < s):
                    possible.update(s for s in pairs if s < t)
            changed = max(changed, len(possible))
    assert changed == 3

    # Orient all games and test actual good complements. In the tight case
    # count good complements in which all four members have an internal win.
    edges = list(combinations(range(6), 2))
    tight = 0
    for mask in range(1 << len(edges)):
        wins = [0]*6
        for j, (a, b) in enumerate(edges):
            if mask & (1 << j):
                a, b = b, a
            wins[a] |= 1 << b
        if 0 in wins:
            continue
        good = []
        for a, b in edges:
            complement = 63-(1 << a)-(1 << b)
            if wins[a] & complement and wins[b] & complement:
                good.append(complement)
        assert len(good) >= 12
        if len(good) == 12:
            tight += 1
            assert sum(all(w & s for w in wins) for s in good) >= 3
    assert tight == 320
    print('six colours, changed pairs at most', changed,
          'tight sink-free tournaments', tight, 'of', 1 << len(edges), 'orientations')


def controls():
    assert inner(8, F(1), F(1), F(1)) == F(237, 5)
    # Check the loss allowances independently by taking all families of
    # repeated omissions with sum (multiplicity - 1) at most three.
    Y = range(8)
    masks = {n: list(combinations(Y, n)) for n in range(2, 5)}
    supports = {s: {J for j in range(2, n+1) for J in combinations(s, j)}
                for n in masks for s in masks[n]}

    def loss(groups):
        count = {}
        for group in groups:
            for J in supports[group]:
                count[J] = count.get(J, 0)+1
        return sum(1 if t == 1 else 6-len(J) for J, t in count.items())

    assert sum(comb(5, j) for j in range(1, 5)) == 30
    assert sum(comb(4, j) for j in range(1, 5)) == 15
    bounds = [0]
    bounds.append(max(loss([s]) for s in masks[2]))
    bounds.append(max([loss([s]) for s in masks[3]]+
                      [loss([s, t]) for s in masks[2] for t in masks[2]]))
    bounds.append(max([loss([s]) for s in masks[4]]+
                      [loss([s, t]) for s in masks[3] for t in masks[2]]+
                      [loss([s, t, u]) for s in masks[2]
                       for t in masks[2] for u in masks[2]]))
    assert bounds == [0, 1, 4, 11]
    print('unit payment at eight', F(237, 5), 'losses', *bounds)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    six_colour_controls()
    controls()
    outside = []
    for m in range(9, 34):
        _, least, _, _ = prices(m)
        if not 12 <= m <= 22:
            outside.append(m*least-(112-2*m))
    assert min(outside) > 0
    print('outside m = 12..22, minimum C028 excess', min(outside))
    print('First comparison, excesses over the middle budget')
    for m in range(12, 23):
        first(m)
    print('Second comparison, scaled excesses')
    for m in range(12, 23):
        second(m)


if __name__ == '__main__':
    main()
