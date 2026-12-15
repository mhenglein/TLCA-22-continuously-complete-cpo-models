"""Local price bounds for notes/2026-12-15-a040-liftprices.md. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache

from a040_overnight_119 import tournaments
from a040_overnight_122 import projected as before, increment
from a040_overnight_heavy import POSITIONS, accessible, heavy
from a040_overnight_delete import partitions, pressure
from a040_overnight_triangledelete import levels
from a040_overnight_eleven import eleven
from a040_overnight_ninesize import ninesize


def strict():
    counts = {}
    for R in tournaments(7):
        if not min(R):
            continue
        good = [J for J in range(128) if 2 <= J.bit_count() <= 4
                and all(w & ~J for i, w in enumerate(R) if J >> i & 1)]
        exact = [J for J in good if all(w & ~J for w in R)]
        row = (len(good), sum(J.bit_count() == 2 for J in good),
               sum(J.bit_count() <= 3 for J in exact),
               sum(J.bit_count() == 2 for J in exact))
        t = sum(w.bit_count() == 1 for w in R) == 3
        if t:
            assert row == (53, 18, 10, 6)
        else:
            assert all(i >= j for i, j in zip(row, (60, 19, 16, 9)))
        counts[t] = counts.get(t, 0)+1
    print('Tournaments with and without the triangle', counts[True], counts[False])


@cache
def projected(m, r):
    p = F(1, m-3)
    old = max(before(m, r), eleven(m, r), ninesize(m, r))
    if r == 7:
        assert old == 19*F(1, m-4)+41*p
        return old+(16+F(18, m-5))*p/(m-4)
    if r >= 13 and r <= 19:
        return max(old, (POSITIONS[r]-r)*p)
    return old


@cache
def frontier(n, m, r, e, G, d=0):
    """Pareto minima (total deficit, nonincident increment, f=2 request)."""
    t = m-1-r
    p = F(1, m-3)
    if r == 8 and 15 <= m <= 20:
        cases = [(heavy(n, m, e, G, d, L), L) for L in (5, 35)]
    else:
        cases = [(0, 0)]
    rows = []
    for D, x, z, N in levels(r, e, t, G):
        for cap, L in cases:
            deficit = max(t+D, cap)
            A = x*p
            if r == 8:
                gain = increment(m, r, 0, 0)
                if L == 35:
                    gain = max(gain, 6*p)
                A += gain
            if n == 122 and m == 15 and r == e == 8 and L == 5:
                # If Delta < 14, at least seven additional positions are needed.
                rows.append((max(deficit, 13), max(A, gain+7*p), N))
                deficit = max(deficit, 14)
            if deficit <= e*(t+1)-(m-1+d):
                rows.append((deficit, A, N))
    answer = []
    for D, A, N in sorted(rows):
        if not any(B <= A and K <= N for _, B, K in answer):
            answer.append((D, A, N))
    return tuple(answer)


def fifteen():
    costs = accessible(122, 15, 8, 5)
    assert costs[7:] == (14, 16)
    print('15 costs', *costs)
    rows = [(s, pressure(7, 8, s)) for n in range(6, 14)
            for s in partitions(n, 6, 7) if s[0] >= 6]
    print('15 pressure', rows)
    assert [(s, pair) for s, pair in rows if pair] == [((6, 2, 2, 1, 1, 1), (7, 9))]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    strict()
    fifteen()
    for n in (122, 123, 124):
        for m in (19, 20):
            print(n, m, 'arbitrary lifts',
                  *(heavy(n, m, e, e, 0, 35) for e in range(8, m)))
    print('m, seven-index price, gain in mL7')
    for m in range(10, 31):
        value = projected(m, 7)
        assert (16+F(18, m-5))/(m-4) <= 4
        print(m, value, m*(value-before(m, 7)))
