"""Exact arithmetic for notes/2026-12-15-a040-115.md.

Run python3 -B results/a040_overnight_115.py with assertions enabled.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb

from a040_overnight_seven import prices, used


def inner_rows(r, p, c, d):
    """Costs at one of r indices, for 9 <= r <= 11 without compression."""
    alpha, gamma = p/(r-3), c/(r-4)
    q = gamma-alpha
    u = {j: min(d/(r-j), (d-alpha-(r-j-2)*gamma)/2)
         for j in range(5, r-1)}
    U, Z = u[5], u[6]
    eps = min([U-gamma]+[u[j+1]-u[j] for j in range(5, r-2)])
    assert eps >= 0 and q >= 0
    assert gamma-alpha/2 == min(c/(r-4), (c-alpha-(r-6)*gamma)/2)
    assert all((r-j)*price <= d and 2*price+alpha+(r-j-2)*gamma <= d
               for j, price in u.items())
    ordinary = 3*U+3*gamma+(r-7)*min(eps, q)
    exclusive = 4*U+2*gamma-alpha/2+(r-7)*eps
    maximum = 23*alpha+3*q+min(ordinary, exclusive)
    five = 2*U+3*Z+10*alpha+10*min(gamma, 2*alpha)+(r-8)*eps
    six = 6*U+20*alpha+min(3*alpha, 2*alpha+4*q,
                           alpha+5*q+Z-U, 6*q+3*(Z-U))
    small = 7*U+20*alpha+min(2*alpha, alpha+6*q, alpha+3*(Z-U), 9*q)
    large = min(7*Z+18*alpha+min(Z, (r-8)*eps), 8*u[7]+16*alpha)
    return maximum, five, six, small, large


def check(m):
    M = 113-2*m
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    a, _, general, _ = prices(m)
    inc = {r: a[r+1]-a[r] for r in range(7, m-1)}
    assert all(x > 0 for x in inc.values())
    assert list(inc.values()) == sorted(inc.values())

    def cost(r, nonincident):
        bonus = min(a[r], (m-r-1)*inc.get(r, 0))
        return m*(r*a[r]+bonus+nonincident)-M

    margins = {7: cost(7, 19*c+36*p)}
    inside = []
    for r in range(9, m):
        if r >= 12:
            margins[r] = cost(r, max(0, 62-2*r)*p)
            continue
        free = 10*c+15*p+min(5*c+20*p, 6*c+18*p)
        compressed = general[r-1]-(r-1)*a[r-1]
        terms = inner_rows(r, p, c, d)
        inside.extend((cost(r, r*v), r, j) for j, v in enumerate(terms, 1))
        margins[r] = cost(r, min(free, compressed, r*min(terms)))
    other, index = min((v, r) for r, v in margins.items())
    assert other > 0

    # Test the eight-cover directly by the forced tree.
    level = 15*c+35*p
    eight = cost(8, level)
    print(m, 'other minimum', other, 'at', index, 'eight', eight)
    if eight > 0:
        return min(inside)
    assert 13 <= m <= 19
    base = m*(8*a[8]+level)-M
    t = (-base)//(8*m*inc[8])
    h = 5-t
    assert 1 <= h <= 5
    assert base+8*m*inc[8]*(t+1) > 0
    assert M-32 < 58
    candidates = [r for r in range(9, m) if used(r) <= M-32]
    if candidates:
        z, r = min((margins[r], r) for r in candidates)
        gap = h*z+(m-h)*eight
        assert gap > 0
        print('  t', t, 'h', h, 'witness minimum', z, 'at', r, 'gap', gap)
    else:
        print('  t', t, 'h', h, 'no witness')
    return min(inside)


def controls():
    # Leaf counts by number of negative answers, globally and below a yes.
    assert [comb(6, j) for j in (2, 3, 4)] == [15, 20, 15]
    assert sum(comb(5, j) for j in (2, 3, 4)) == 25
    print('Tree middle leaves', 50, 'under each positive root', 25)

    # The two-extra case. Allow every ordered pair of extra supports.
    # A variant on a pair covering a third colour forces both containing
    # four-sets as extras. An extra used on the pair must have size 2 or 3.
    labels = set(range(5))
    sets = [frozenset(c) for n in range(5) for c in combinations(labels, n)]
    loss = 0
    for a in sets:
        for b in sets:
            extras = {a, b}
            possible = {e for e in extras if len(e) == 2}
            for triple in extras:
                if len(triple) == 3 and all(triple | {x} in extras
                                             for x in labels-triple):
                    possible.update(frozenset(c) for c in combinations(triple, 2))
            loss = max(loss, sum(0 not in pair for pair in possible))
    assert loss == 2
    print('Two extras, maximum pair losses', loss, 'of six')

    # Six equal sizes with one extra. X = 0..4, distinguished a = 0,
    # i = 5 and y = 6. Check every possible remaining incident value.
    for r in range(9, 12):
        H = set(range(5, r))
        four = [(H-{6}) | {j} for j in range(1, 5)]
        trials = 0
        for A in combinations(H | {0}, r-5):
            if 0 not in A:
                continue
            # B contains y, omits a, meets X at most once.
            for E in combinations(range(1, r), r-5):
                B = set(E)
                if 6 not in B or len(B-H) > 1:
                    continue
                if set.intersection(*four, set(A), B) != {5}:
                    continue
                trials += 1
                z, = B-H
                rows = [B | D for D in four if z not in D]
                assert len(rows) == 3 and all(len(D) == r-3 for D in rows)
                assert len({frozenset(D) for D in rows}) == 3
        print('Equal incident sizes at', r, 'remaining cases', trials)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    controls()
    least = min(check(m) for m in range(11, 24))
    print('Least uncompressed inner excess', least[0], 'at r', least[1], 'row', least[2])
