"""Exact finite comparison for notes/2026-12-15-a040-117.md.

Run python3 -B results/a040_overnight_117.py with assertions enabled.
"""
from fractions import Fraction as F

from a040_overnight_seven import prices
from a040_overnight_115 import inner_rows
from a040_overnight_marks import count
from a040_overnight_delete import bounds


def projected(m, r):
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    if r == 7:
        return 19*c+36*p
    if r == 8:
        return 15*c+35*p
    if r >= 12:
        return max(0, 62-2*r)*p
    a, _, general, _ = prices(m)
    free = 10*c+15*p+min(5*c+20*p, 6*c+18*p)
    compressed = general[r-1]-(r-1)*a[r-1]
    return min(free, compressed, r*min(inner_rows(r, p, c, d)))


def rows(m, r):
    """Yield (cost, e, extra deficit, unlisted, unlisted + strict)."""
    a = prices(m)[0]
    base = projected(m, r)
    if r == 7 and m >= 24:
        yield base+7*a[7], 7, 0, 0, 0
        return
    steps = [a[l+1]-a[l] for l in range(r, m-1)]
    assert all(x > 0 for x in steps) and steps == sorted(steps)
    t = m-r-1
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    gain = c-p if r == 8 else F(0)
    assert 0 <= gain <= p and gain <= d-c
    for e in range(r, m):
        for extra, x, z in bounds(7, r, e, t):
            assert extra >= 0 and 0 <= x <= z
            j, l = divmod(t+extra, e)
            if j+(l > 0) > t:
                continue
            incident = (e-l)*a[r+j]+(l*a[r+j+1] if l else 0)
            yield base+incident+(p-gain)*x+gain*z, e, extra, x, z


def check(m):
    M = 115-2*m
    a = prices(m)[0]
    margin = {}
    for r in range(7, m):
        margin[r] = m*min(rows(m, r))[0]-M
    other, index = min((v, r) for r, v in margin.items() if r != 8)
    assert other > 0
    print(m, 'non-eight minimum', other, 'at', index, 'eight', margin[8])
    if margin[8] > 0:
        return other
    t = m-9
    u = max(j for j in range(t+1) if m*(projected(m, 8)+8*a[8+j]) <= M)
    h = 6-u
    assert 1 <= h <= 7
    candidates = [r for r in margin if count(r) <= M-32]
    assert 8 not in candidates
    witness, r = min((margin[r], r) for r in candidates)
    gap = h*witness+(m-h)*margin[8]
    assert gap > 0
    print('  max deficit', u, 'witnesses', h, 'minimum', witness, 'at', r, 'gap', gap)
    print('  eight minimizing e, added deficit, x, z', *min(rows(m, 8))[1:])
    return other


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    print('Least non-eight excess', min(check(m) for m in range(11, 26)))
