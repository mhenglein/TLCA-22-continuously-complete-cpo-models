"""Nine-cover deficits at budget 124. Python 3.12.4."""

from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

from a040_overnight_delete import partitions, pressure
from a040_overnight_heavy import POSITIONS
from a040_overnight_heavy9 import price
from a040_overnight_private import width
from a040_overnight_triangledelete import triangle_pressure
from a040_overnight_unitcut import allowed


def repairs(s, a, h):
    """Ordinary omissions, surplus partners and core capacity."""
    v = s.count(1)
    w = len(s)-v
    if not v or a > 10 or (a == 10 and v <= 6):
        return True
    for q in range(6, a+2):
        if comb(q, 5) < 2*v:
            continue
        for core in range(h+1):
            u = q-core
            if u > w:
                continue
            for b in (4, 5):
                j = q-b
                start = u-j
                if s[start]+h-1-int(core == 2)+w-u > 4:
                    continue
                blocks = 1+sum(2**x-1 for x in s[start:u])
                if blocks+int(b == 5) < 2*(v+j)+1:
                    break
            else:
                return True
    return False


@cache
def profiles(m, e, triangle=False):
    """All profiles to Delta=m+5. In the sparse case test just sum(s)."""
    t = m-10
    assert 16 <= m <= 21 and e in (9, 10, 11)
    assert not triangle or e == 10
    rows = []
    for delta in range(t, m+6):
        for s in partitions(delta-7*triangle, t-triangle, e-1):
            p = triangle_pressure(9, t, s) if triangle else pressure(7, e, s)
            if p is None or p[0] or (not triangle and not allowed(s)):
                continue
            if repairs(s, m-1-e, 1+triangle):
                rows.append((delta, s))
    return tuple(rows)


@cache
def choices(m, e, seq, touched, miss):
    """Options grouped by outside allowance, keeping a fixed unchosen count."""
    positions = POSITIONS | {12: 53, 20: 52}
    out = {}
    for r in range(7, m):
        c = 124-2*m-e-21-positions[r]+touched
        for size in range(2, min(m-8-miss, m+1-r)+1):
            for j in (r-1, r):
                D = m-size-j
                for v in range(min(D, 8)+1):
                    t = j-8+v
                    if not 0 <= t <= len(seq):
                        continue
                    for f in range(1+int(j == r)):
                        if c < f:
                            continue
                        a = 8-v if v+f else 0
                        if t:
                            a = min(a, max(0, seq[t-1]-2+f))
                        lifts = width(v+f)+a
                        if not f:
                            lifts = min(lifts, 4)
                        outside = max(0, j-lifts-touched)
                        cost = m-8-size+touched*max(1, r-9)
                        out.setdefault(c-f, set()).add((cost, v, outside))
    return {c: sorted(group) for c, group in out.items()}


@cache
def required(m, e, seq, k, touched=0, miss=False):
    """Keep k heavy labels in all, of which touched many have an extra."""
    ordinary = choices(m, e, seq, 0, miss)
    other = choices(m, e, seq, 1, miss) if touched else {}
    best = 1000
    for group, special in product(combinations_with_replacement(ordinary, k-touched),
                                  combinations_with_replacement(other, touched)):
        counts = group+special
        total = 0
        for c, marked in [(z, False) for z in group]+[(z, True) for z in special]:
            for cost, v, outside in (other if marked else ordinary)[c]:
                repeats = sum(z <= outside-2 for z in counts)-int(c <= outside-2)
                if repeats <= v:
                    total += cost
                    break
            else:
                break
        else:
            best = min(best, total)
    return best


def envelope(rows):
    return tuple(max(col) for col in zip(*(s for delta, s in rows)))


@cache
def sparse(m, e, G):
    rows = profiles(m, e)
    low = min((d for d, s in rows), default=m+6)
    if m == 16:
        return low, low
    if m == 17 and e == 11 and G <= 7:
        seq = envelope([(d, s) for d, s in rows if d <= 17])
        assert seq[0] <= 5 and seq[1] <= 4
        assert min(required(m, e, seq, 5, j) for j in range(3)) >= 18
        return low, 18

    small = [(d, s) for d, s in rows if s[0] <= 4]
    large = [(d, s) for d, s in rows if s[0] >= 5]
    req = required(m, e, envelope(small), 15-e) if small else m+6
    if m == 17 and e == 10 and G <= 8:
        seq = envelope([(d, s) for d, s in large if d <= 17])
        assert seq == (5, 3, 2, 2, 2, 2, 1)
        assert required(m, e, seq, 5) >= 18
        assert required(m, e, seq, 5) >= 18
        assert min(required(m, e, seq, 5, j, True) for j in range(2)) >= 18
        large = [(max(d, 18), s) for d, s in large]
    high = min([m+6]+[d for d, s in large]+[max(d, req) for d, s in small])
    return low, high


@cache
def bounds(m, e, G):
    """At X=0, Delta unconditionally and when lifts cost less than price(m)."""
    assert 16 <= m <= 21 and e in (9, 10, 11) and 0 <= G <= e
    if e == 9:
        return sparse(m, e, G)
    if e == 10:
        dense = min([m-10+19, m+6]+[d for d, s in profiles(m, 10, True)])
    else:
        dense = m+int(m >= 17)
    if G < 18-e:
        return dense, dense
    x, y = sparse(m, e, G)
    return min(x, dense), min(y, dense)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print("m, price, then (unconditional, below price) by (e,G)")
    pairs = ((9, 9), (10, 7), (10, 8), (10, 10), (11, 7), (11, 11))
    print(*pairs)
    for m in range(16, 22):
        print(m, price(m) if m > 16 else "-", *(bounds(m, *pair) for pair in pairs))
    for m in range(17, 22):
        for e in (9, 10, 11):
            seq = envelope([(d, s) for d, s in profiles(m, e) if s[0] <= 4])
            print(m, e, "envelope", seq, "required", required(m, e, seq, 15-e))
    for e in (10, 11):
        seq = envelope([(d, s) for d, s in profiles(17, e) if d <= 17 and
                        (e == 11 or s[0] >= 5)])
        print(17, e, "special", seq, *(required(17, e, seq, 5, j, e == 10)
                                       for j in range(e-8)))
