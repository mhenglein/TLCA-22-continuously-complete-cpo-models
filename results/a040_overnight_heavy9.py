"""Comparison for notes/2026-12-15-a040-heavy9.md. Python 3.12.4."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement

from a040_overnight_delete import partitions, pressure
from a040_overnight_heavy import POSITIONS
from a040_overnight_nine49 import fortynine
from a040_overnight_private import width


@cache
def price(m):
    """The second alternative at n=123, e=r=9, X=0."""
    assert 17 <= m <= 21
    p, c, d = (F(1, m-i) for i in (3, 4, 5))
    g = c-p
    A, B = (d-p)/4, g/5
    S = min(6*A, 11*A/3+6*B)
    result = min(51*p+24*g, fortynine(m))
    assert result <= min(50*p+71*A, 51*p+9*S)
    assert 5*10*A+4*S >= 71*A
    assert F(28, 3)*A+3*B >= 10*A
    assert 32*A+7*S >= 71*A
    assert 10*A >= 7*A+3*B >= max(S, 8*A)
    assert 16*A+4*S+4*(7*A+3*B) >= 71*A
    assert 3*A+6*B >= 5*A
    for a in range(1, 5):
        for b in range(1, 5):
            k = a+b
            if k >= 5:
                assert 16+6*k+2*a*b+8*(8-k) >= 71
    return result


def envelope(m):
    """All sorted omission profiles at Delta <= m, with no unlisted position."""
    t = m-10
    rows = []
    for delta in range(t, m+1):
        for seq in partitions(delta, t, 8):
            status = pressure(7, 9, seq)
            if status is not None and status[0] == 0:
                rows.append(seq)
    assert rows
    bounds = tuple(map(max, zip(*rows)))
    assert bounds[0] <= 5 and bounds[1] <= 4
    return len(rows), bounds


def maximum(seq, j, D, full):
    """Upper bound on the selected incidents that can be listed lifts."""
    best = -1
    for v in range(min(8, D)+1):
        t = j-8+v
        if not 0 <= t <= len(seq):
            continue
        a = 8-v
        if t:
            a = min(a, max(0, seq[t-1]-1-int(not full)))
        if not full and not v:
            a = 0
        best = max(best, a+width(v+int(full)))
    return best


def required(m, seq):
    """Minimum deficit forced by five labels with 21 physical omissions."""
    positions = POSITIONS | {20: 52}
    options = {}
    for r in range(7, m):
        c = 123-2*m-9-21-positions[r]
        if c < 0:
            continue
        for size in range(2, min(m-8, m+1-r)+1):
            for j in (r-1, r):
                D = m-size-j
                if D < 0:
                    continue
                listed = maximum(seq, j, D, j == r)
                if listed < 0:
                    continue
                if j == r-1:
                    listed = min(listed, 4)
                O = max(0, j-listed)
                options.setdefault(c, set()).add((size, D, O))

    best = 1000
    for group in combinations_with_replacement(options, 5):
        total = 0
        for c in set(group):
            sizes = [s for s, D, O in options[c]
                     if sum(z <= O-2 for z in group)-int(c <= O-2) <= D]
            if not sizes:
                break
            total += group.count(c)*(m-8-max(sizes))
        else:
            best = min(best, total)
    assert m < best < 1000
    return best


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("m price excess over 51p in g, surviving profiles, envelope, required deficit")
    for m in range(17, 22):
        count, seq = envelope(m)
        p, g = F(1, m-3), F(1, (m-3)*(m-4))
        value = price(m)
        print(m, value, (value-51*p)/g, count, seq, required(m, seq))
