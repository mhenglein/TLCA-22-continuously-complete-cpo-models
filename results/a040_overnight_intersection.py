"""Exact comparisons at cost 112. Python 3.12 with assertions enabled."""
from fractions import Fraction as F
from math import ceil
from a040_overnight_seven import prices, used


def test(m, n=112):
    budget = n-1-2*m
    a, least, g, nonfree = prices(m)
    if not 12 <= m <= 21:
        assert m*least > budget
        return m*least - budget
    nonfree[7] = g[7]
    step = {r: min((a[t+1]-a[t] for t in range(r, m-1)), default=F(0)) for r in g}
    add = {r: min(a[r], (m-1-r)*step[r]) for r in g}
    # A witness of 30 omissions has at most budget-30 used positions.
    heavy = [r for r in range(6, m) if used(r) <= budget-30]
    candidates = [g[r]+add[r] for r in heavy if r >= 8]
    if m == 12:
        assert budget-30 == 57
        p, c, d = (F(1, m-j) for j in (3, 4, 5))
        candidates.extend((4*a[8]+2*a[7]+18*d+14*c+18*p,
                           7*a[7]+15*c+35*p+18*(d-c)+17*(c-p)))
    else:
        assert all(r >= 8 for r in heavy)
    first = None if not candidates else 6*min(candidates)+(m-6)*least-budget
    assert first is None or first > 0

    # r=6 and r=7 with sink are excluded. A free five-set at r>=8
    # gives 30 omissions at one label, bounding the maximum cover size.
    base = {r: g[r]+add[r] for r in g}
    second = min((base[r]+(m-1)*min(base.values())-budget
                  for r in heavy if r >= 8), default=None)
    assert second is None or second > 0
    excess = {r: m*(nonfree[r]+add[r])-budget for r in g}
    low = min(excess.values())
    print(m, first or '-', second or '-', low)
    if low > 0:
        return
    assert {r for r in g if excess[r] <= 0} == {9}
    assert m in (16, 17, 18)
    peak = max(r for r in g if excess[r]+(m-1)*low <= 0)
    few = max(t for t in range(m+1) if t*min(excess[7], excess[8])+(m-t)*low <= 0)

    # At a cheapest centre the next step or one more incident value is too dear.
    assert step[9] == a[10]-a[9] > 0
    deficit = m-1-9
    gap = m*(nonfree[9]+min(a[9], (deficit+1)*step[9]))-budget
    assert gap > 0 and few + deficit//2 < 9
    capacity = 9*(budget - used(peak))
    need = 9*8 + 2*45 + ceil(F(9*15, 6)) + ceil(F(9*5, 5)) + 7*6
    assert need == 236 and capacity < need
    print('  peak <=', peak, 'below nine <=', few,
          'next excess', gap, 'omissions', need, '>', capacity)


def check():
    outside = [test(m) for m in range(9, 34) if not 12 <= m <= 21]
    print('outside 12..21, minimum excess', min(outside))
    print('m, six witnesses / free five-set / unrestricted price after exclusions')
    for m in range(12, 22):
        test(m)


if __name__ == '__main__':
    check()
