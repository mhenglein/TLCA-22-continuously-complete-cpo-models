"""Checks for notes/2026-12-15-a040-nine49.md, Python 3.12.4."""

from fractions import Fraction as F
from itertools import combinations

import a040_overnight_ninecross as prior


# F, B, C, H, U, G, J at (m, shift) = (17, 10), measured in g/360.
RATES = (20855, 21417, 21725, 20643, 22876, 23161, 25920)
TARGET = 195354


def prices():
    old, restore = prior.local(17, 10)
    assert restore == 49*F(3, 182)
    a, b, U, Z, W, d = 600, 792, 1095, 1460, 1890, 4380
    q, z = b-a, Z-U
    assert [min(F(d, k), F(d-a-(k-2)*b, 2)) for k in (4, 3, 2)] == [U, Z, W]
    assert W-Z >= z and U*4 == d
    assert tuple(v*182*360+(3*q if i in (4, 5) else 0) for i, v in enumerate(old)) == RATES
    f, B, C, _, nonsink, seven, _ = RATES
    S, R = 6*U+20*a, 7*U+20*a
    assert B == S+a+6*q+3*z
    assert d+2*W+10*(a+b)+a-q >= B+2*z
    for t in range(9):
        k = max(3, t)
        if t <= 5:
            five = max(f, 10*(a+b)+(5-k)*U+(k-t)*Z+t*W)
            assert five+3*(a-q) >= C+300*t
        if t <= 6:
            assert S+2*a+5*q+(3+t)*z >= C+300*t
        if t <= 7:
            gain = min(6*q+(max(1, t)+t)*z, (max(4, t)+t)*z, max(3, t)*(W-U))
            assert R+a+gain >= C+300*t
        assert R+U+10*q+2*t*z >= C+300*t
    assert min(S+5*a+2*z+3*q, R+5*a+3*q, 7*Z+23*a) >= nonsink
    assert min(7*Z+20*a+z+3*q, 7*Z+21*a+z, 8*Z+20*a) >= seven
    assert TARGET == 49*3600+F(1053, 20)*360
    print("Prices F B C H U G J in g/360", RATES)


def duplicate_test(rows, exact, tight):
    for x, marks in rows.items():
        k = marks.bit_count()
        if k < 6:
            continue
        pairs = []
        for i, j in combinations(prior.SUBSETS[marks], 2):
            if rows.get(i, 0) >> j & 1 or rows.get(j, 0) >> i & 1:
                continue
            pair = (1 << i) | (1 << j)
            triple = pair | (1 << x)
            if pair & tight and any(m & triple == triple for m in exact.values()):
                continue
            if k == 6 or any(not pair & p for p in pairs):
                break
            pairs.append(pair)
        else:
            return False
    return True


def tiny(rows, roles):
    rates = (0, 365, 300, 0)
    score = 0
    for x, p in rows.items():
        k = roles[x]
        if k not in (1, 2, 3):
            continue
        others = [roles[y] for y, m in rows.items() if p | m == 511 and roles[y] in (1, 2, 3)]
        score += rates[k]*len(others)
        if k == 1:
            score -= sum(sorted((rates[k]+rates[i] for i in others), reverse=True)[:2])
    return score


def heavy(rows, indices, tight):
    score = 0
    for x in indices:
        forced = 0
        for p in rows.values():
            if p >> x & 1:
                forced |= p & rows[x] & tight
        if forced.bit_count() >= 3:
            score += 730
    return score


def possible(profile, need):
    f, b, c, h, u, g, j = profile
    roles = [i for i, k in enumerate((f, b, c, h, g, u, j)) for _ in range(k)]
    sizes = [7]*f+[6]*b+[5]*(c+h+g)
    forbidden = sum(1 << i for i, k in enumerate(roles) if k in (3, 5))
    barred = 511 ^ ((1 << f)-1)
    exact = range(f+b, f+b+c+h)
    tight = sum(1 << i for i in exact)
    indices = range(f, f+b)
    optional = indices if b <= 5 else ()
    n = len(sizes)
    assert len(roles) == 9

    def complete(rows):
        if max(tiny(rows, roles), heavy(rows, indices, tight)) >= need:
            return False

        def extend(i, chosen):
            if not duplicate_test(rows, chosen, tight) or not prior.packing(rows, chosen, tight):
                return False
            if i == len(optional):
                return True
            x = optional[i]
            return any(extend(i+1, chosen | {x: rows[x] ^ (1 << y)}) for y in prior.SUBSETS[rows[x]])

        return extend(0, {x: rows[x] for x in exact})

    def search(options, rows):
        if len(rows) == n:
            return complete(rows)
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


def fortynine(m):
    """M=49 outside compression and a free five-set, on the full list of lifts."""
    assert 13 <= m <= 26
    p, c, d = (F(1, m-i) for i in (3, 4, 5))
    return 49*p+min(a*(c-p)+b*(d-p) for a in range(50) for b in range(50-a)
                    if 6*a+13*b >= 316)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    prices()
    tested = 0
    for profile in prior.vectors(7, 9):
        if profile[0] > 7 or profile == (0, 0, 0, 8, 0, 0, 1):
            continue
        need = TARGET-sum(r*k for r, k in zip(RATES, profile))
        if need > 0:
            assert not possible(profile, need), profile
            tested += 1
    print("Profiles checked below", TARGET, tested)
    print("m price at M=49 ratio to p excess over 51p in g")
    for m in range(13, 27):
        p, g = F(1, m-3), F(1, (m-3)*(m-4))
        value = fortynine(m)
        assert value >= 49*p+F(1053, 20)*min(1, F(12*(m-4), 13*(m-5)))*g
        print(m, value, value/p, (value-51*p)/g)
