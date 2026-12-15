"""Exact checks for notes/2026-12-15-a040-marks.md. Python 3.12.4."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil

from a040_overnight_seven import prices
from a040_overnight_115 import inner_rows


def count(r, small=False):
    if small:
        return r+50
    return {7: 62, 8: 58, 9: 55, 10: 53}.get(r, 62-r)


def price(m, r):
    """Lower bound on m w_i - M for a centre outside the small cases."""
    M = 115-2*m
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    a, _, g, _ = prices(m)
    first = 0 if r == m-1 else (m-1-r)*(a[r+1]-a[r])
    base = r*a[r]+min(a[r], first)
    if r == 7:
        more = 19*c+36*p
    elif r == 8:
        more = 15*c+35*p
    elif r <= 11:
        more = min(10*c+15*p+min(5*c+20*p, 6*c+18*p),
                   g[r-1]-(r-1)*a[r-1], r*min(inner_rows(r, p, c, d)))
    else:
        more = max(0, 62-2*r)*p
    return m*(base+more)-M


def bounds():
    for r in (9, 10, 11):
        entries = [r*x for x in inner_rows(r, F(1), F(1), F(1))]
        print(r, 'unit minimum', min(entries), 'positions', r+ceil(min(entries)))
        assert r+ceil(min(entries)) == count(r)
    outside = []
    for m in range(9, 34):
        M = 115-2*m
        a, low, _, _ = prices(m)
        floor = m*low-M
        if m < 11 or m > 25:
            outside.append((floor, m))
            continue
        cap = {r: M-30-count(r) for r in range(7, m)}
        cap[6] = M-30-count(6, True)
        assert cap[7] <= M-30-count(7, True) <= cap[6]
        assert all(s <= r+23-2*m <= 22-m for r, s in cap.items())
        if m in (11, 12, 13):
            steps = [a[j+1]-a[j] for j in range(7, m-1)]
            assert min(steps) > 0 and steps == sorted(steps)
            cost = {r: price(m, r) for r in range(7, m)}
            if m == 11:
                gap = 5*floor+6*min(cost.values())
            elif m == 12:
                assert 112-M-12 == 9 and cap[7] < 0
                assert all(r == 11 for r, s in cap.items() if s >= 9)
                gap = 6*floor+min(cost[r] for r in range(8, m))+5*min(
                    cost[r] for r in range(9, m))
            else:
                assert 112-M-12 > max(cap.values()) and cap[7] < 0
                gap = 7*floor+min(cost[r] for r in range(11, m))+5*min(
                    cost[r] for r in range(10, m))
            print(m, 'unrestricted', floor, 'row bounds', *cost.values(), 'gap', gap)
            assert gap > 0
        if m in (12, 13, 14):
            if m == 14:
                assert 112-M-12 > max(cap.values())
            print(m, 'cap for six / seven with sink / eight and higher',
                  cap[6], M-30-count(7, True), *(cap[r] for r in range(8, m)))
        if m >= 15:
            possible = [r for r, s in cap.items() if s >= 0 and r < m-5]
            if m <= 17:
                assert possible == [m-6] and cap[m-6] == 0
                print(m, 'only eligible r below m-5', m-6, 'slack', 0)
            else:
                assert not possible
    assert min(outside)[0] > 0
    print('Outside 11..25, minimum excess', *min(outside))


def crossing():
    sets = [set(t) for j in range(1, 5) for t in combinations(range(6), j)]
    assert len(sets) == 56
    assert sum({0, 1} <= t for t in sets) == 11
    assert sum(0 in t and 1 not in t for t in sets) == 15
    print('Listed values containing two prescribed marks', 11)
    print('Two distinct marks, first present and second absent', 15)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    crossing()
    bounds()
