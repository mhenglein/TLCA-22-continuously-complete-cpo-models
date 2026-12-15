"""Exact checks for notes/2026-12-15-a040-antichain.md.

Run python3 -B results/a040_overnight_antichain.py with assertions enabled.
"""
from fractions import Fraction as F
from itertools import combinations

from a040_overnight_seven import inner, prices, used


def subsets(s, lo, hi):
    return [frozenset(t) for j in range(lo, hi+1) for t in combinations(s, j)]


def lists():
    rows = subsets(range(6), 1, 4)
    assert len(rows) == 56
    assert sum(0 not in row for row in rows) == 30
    assert sum(0 not in row and 1 not in row for row in rows) == 15
    # Dropping the index 0 from a common row, except the singleton.
    images = [row-{0} for row in rows if 0 in row and len(row) >= 2]
    assert len(images) == len(set(images)) and all(row in rows for row in images)
    widths = []
    for n in range(4):
        poset = subsets(range(n), 1, n)
        width = max(len(f) for f in subsets(poset, 0, len(poset))
                    if all(not (a < b or b < a) for a, b in combinations(f, 2)))
        assert width == n
        widths.append(width)
    print('List / missing one / missing two', 56, 30, 15)
    print('Widths on nonempty subsets of 0..3 labels', *widths)


def positions():
    assert inner(8, F(1), F(1), F(1)) == F(237, 5)
    assert [used(r) for r in range(6, 10)] == [56, 57, 56, 54]
    outside = []
    for m in range(9, 34):
        M = 113-2*m
        if not 11 <= m <= 23:
            _, low, _, _ = prices(m)
            outside.append((m*low-M, m))
            continue
        caps = {r: M-30-used(r) for r in range(6, m)}
        assert all(s <= r+21-2*m <= 20-m for r, s in caps.items())
        if m >= 14:
            assert all(r >= m-5 and s <= r-7 for r, s in caps.items() if s >= 0)
        if m in (12, 13):
            assert M-30 < 60
            assert 2*(111-M) > 5*max(caps.values())
            print(m, 'reciprocal marks would require', 2*(111-M),
                  'omissions, available at most', 5*max(caps.values()))
        if m == 13:
            assert [caps[r] for r in range(6, 10)] == [1, 0, 1, 3]
        if m == 12:
            assert caps[8] == 3 and M-30-57 == 2
    assert min(outside) == (F(16, 665), 24)
    print('Outside 11..23, least C028 excess', min(outside)[0], 'at', min(outside)[1])


def costs(m, r):
    M = 113-2*m
    a, low, general, nonfree = prices(m)
    steps = [a[j+1]-a[j] for j in range(r, m-1)]
    assert m+1-r == 5 and steps[0] > 0 and steps == sorted(steps)
    extra = min(a[r], 3*steps[0])
    floor = m*low-M
    here = m*(general[r]+extra)-M
    above = m*min(general[j] for j in range(r+1, m))-M
    if m == 11:
        assert (extra, floor, here, above) == (F(3, 16), -F(83, 112), F(107, 56), F(151, 56))
        gap = 6*here+5*floor
        assert gap == F(869, 112)
    else:
        assert (extra, floor, here, above) == (F(3, 20), -F(5, 2), F(7, 6), F(257, 70))
        restricted = m*(nonfree[r]+extra)-M
        assert restricted == F(617, 210) < above
        gap = 5*restricted+here+6*floor
        assert gap == F(6, 7)
        print(m, 'eight-cover without a free five-set', restricted)
    print(m, 'incident addition', extra, 'excesses for all / at', r, '/ above',
          floor, here, above, 'gap', gap)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    lists()
    positions()
    costs(11, 7)
    costs(12, 8)
