"""Checks for notes/2026-12-15-a040-ninesize.md, Python 3.12.4."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, lcm

import a040_overnight_ninecross as prior


def uncharged(rows, indices, tight):
    """No five-incident B, and no tiny pair forced between B indices."""
    if sum((rows[x] | rows[y]) == 511 for x, y in combinations(indices, 2)) > 2*len(indices):
        return False
    for x in indices:
        forced = 0
        for m in rows.values():
            if m >> x & 1:
                forced |= m & rows[x] & tight
        if forced.bit_count() >= 3:
            return False
    return True


def reductions(rows, count, exact):
    """Extra units A/3 beyond the S price forced by directed crossings."""
    total = 0
    for x, p in rows.items():
        if x >= count:
            continue
        delta = 0
        for y in prior.SUBSETS[p]:
            if y in exact and y in rows:
                h = (p & rows[y]).bit_count()
                assert 1 <= h <= 4
                delta += 3 if h == 1 else int(h == 2)
        total += max(0, delta-2)
    return total


@cache
def possible(profile, need=0):
    """As in ninecross, with extra conditions in each of the two cases."""
    if len(profile) == 7:
        f, b, c, h, u, g, j = profile
        roles = [i for i, k in enumerate((f, b, c, h, g, u, j)) for _ in range(k)]
        sizes = [7]*f+[6]*b+[5]*(c+h+g)
        forbidden = sum(1 << i for i, k in enumerate(roles) if k in (3, 5))
        barred = 511 ^ ((1 << f)-1)
        exact = range(f+b, f+b+c+h)
        tight = sum(1 << i for i in exact)
        indices = range(f, f+b)
        optional = indices if b <= 3 else ()
        assert need == 0
    else:
        s, r, u, l, g, j = profile
        roles = [i for i, k in enumerate((s, r, l, g, u, j)) for _ in range(k)]
        sizes = [5]*(s+r+l+g)
        forbidden = 511 ^ ((1 << len(sizes))-1)
        tight = (1 << (s+r))-1
        barred = forbidden | tight
        exact = range(s+r+l)
        optional = ()
        assert need > 0 and j == 0
    n = len(sizes)
    assert len(roles) == 9

    def search(options, rows):
        if len(rows) == n:
            if not need and not uncharged(rows, indices, tight):
                return False
            return prior.can_pack(rows, exact, optional, tight)
        x = min((i for i in range(n) if i not in rows), key=lambda i: (len(options[i]), i))
        groups = {}
        for i in range(9):
            if i != x and i not in rows:
                key = roles[i], tuple(m >> i & 1 for m in rows.values())
                groups.setdefault(key, []).append(i)
        precedences = [(i, j) for group in groups.values() for i, j in zip(group, group[1:])]
        for p in options[x]:
            if any((p >> j & 1) > (p >> i & 1) for i, j in precedences):
                continue
            assigned = rows | {x: p}
            if need:
                if reductions(assigned, s, exact) >= need:
                    continue
                if not prior.extras_possible(assigned, s, tight):
                    continue
            nxt = options.copy()
            if forbidden:
                for y in range(n):
                    if y not in assigned:
                        nxt[y] = {q for q in options[y] if not p & q & forbidden
                                  or not (p >> y & 1 or q >> x & 1)}
            if not all(nxt):
                continue
            valid = True
            for y, q in rows.items():
                if not (p >> y & 1 or q >> x & 1):
                    continue
                common = p & q
                assert not common & forbidden
                targets = common & barred
                if not targets:
                    continue
                for z in prior.SUBSETS[common]:
                    if z >= n:
                        continue
                    if z in assigned:
                        if assigned[z] & targets:
                            valid = False
                            break
                    else:
                        nxt[z] = {w for w in nxt[z] if not w & targets}
                if not valid:
                    break
            if valid and all(nxt) and search(nxt, assigned):
                return True
        return False

    return search([prior.FAMILIES[k][i] for i, k in enumerate(sizes)], {})


@cache
def fifty(m):
    p, c, d = (F(1, m-i) for i in (3, 4, 5))
    A, B = (d-p)/4, (c-p)/5
    S = min(6*A, 11*A/3+6*B)
    R, U, L, G, J = 22*A/3, 20*A/3+3*B, 25*A/3, 10*A, 16*A
    prices = (S, R, U, L, G, J)
    base = 6*S+R+2*L
    assert 50*p+base == prior.fifty(m)[0]
    assert A >= B and 19*A/3+A+9*B >= L+2*A
    assert p+9*S >= base+2*A
    tested = 0
    for v in prior.vectors(6, 9):
        value = sum(x*y for x, y in zip(v, prices))
        if base <= value < base+2*A:
            need = ceil((base+2*A-value)*3/A)
            assert 1 <= need <= 6
            assert not possible(v, need)
            tested += 1
    return 50*p+base+2*A, tested


def shifted(m, e):
    rates, restore = prior.local(m, e)
    p, c, d = (F(1, m-i)-restore/49 for i in (3, 4, 5))
    a, b = p/6, c/5
    U, Z, W = (min(d/k, (d-a-(k-2)*b)/2) for k in (4, 3, 2))
    z, q = Z-U, b-a
    assert d+2*W+10*(a+b)+a-q >= rates[1]+2*z
    assert W-Z >= z
    return rates, restore, z


@cache
def comparison(m):
    free, _, base = prior.comparison(m)
    large, n50 = fifty(m)
    prices = [shifted(m, e) for e in (7, min(10, m-4), m-4)]
    uncharged_goal = max(2*v[0]+5*v[2]+v[3]+v[5]+restore for v, restore, _ in prices)
    charged_goal = max(9*v[1]+2*z+restore for v, restore, z in prices)
    goal = min(free, large, uncharged_goal, charged_goal)
    scale = lcm(*(x.denominator for v, restore, z in prices for x in (*v, restore, z)),
                base.denominator, goal.denominator, charged_goal.denominator)
    scaled = [([int(x*scale) for x in v], int(restore*scale), int(z*scale))
              for v, restore, z in prices]
    n49 = 0
    for profile in prior.vectors(7, 9):
        if profile[0] > 7 or profile == (0, 0, 0, 8, 0, 0, 1):
            continue
        totals = [(sum(x*y for x, y in zip(profile, rates))+restore, z)
                  for rates, restore, z in scaled]
        value = max(a for a, z in totals)
        if int(base*scale) <= value < int(goal*scale) and prior.markers(profile):
            assert max(a+2*z for a, z in totals) >= int(goal*scale)
            assert not possible(profile)
            n49 += 1
    return goal, n50, n49, ("free", "fifty", "ordinary", "surcharge")[
        (free, large, uncharged_goal, charged_goal).index(goal)]


@cache
def ninesize(m, r):
    old = prior.ninecross(m, r)
    if r == 9 and 13 <= m <= 26:
        return max(old, comparison(m)[0])
    return old


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("m L9 L9/p gain in m*L9 additional profiles at 50 and 49, binding case")
    for m in range(13, 27):
        value, n50, n49, reason = comparison(m)
        assert ninesize(m, 9) == value
        print(m, value, (m-3)*value, m*(value-prior.ninecross(m, 9)), n50, n49, reason, flush=True)
