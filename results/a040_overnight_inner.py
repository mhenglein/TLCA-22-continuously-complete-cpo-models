"""Exact checks for notes/2026-12-15-a040-inner.md. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations

from a040_overnight_118 import base


def tournament_check():
    """Check all orientations on six named colours."""
    edges = list(combinations(range(6), 2))
    subsets = [(sum(1 << i for i in J), J) for k in (2, 3)
               for J in combinations(range(6), k)]
    counts = [0, 0]
    for code in range(1 << len(edges)):
        wins = [0] * 6
        for bit, (i, j) in enumerate(edges):
            if code >> bit & 1:
                i, j = j, i
            wins[i] |= 1 << j
        if not all(wins):
            continue
        good = [(mask, J) for mask, J in subsets if all(wins[i] & ~mask for i in J)]
        strict = sum(len(J) == 2 and all(wins[i] & ~mask for i in range(6) if i not in J)
                     for mask, J in good)
        assert len(good) >= 24 or (len(good) == 22 and strict >= 3)
        counts[len(good) >= 24] += 1
    print('nonsink tournaments with 22 good complements or >=24', *counts)


def local(r, p, c, d, shift):
    """Prices in the nonfree case with trivial incident intersections."""
    a, b = p/(r-3), c/(r-4)
    u = {j: min(d/(r-j), (d-a-(r-j-2)*b)/2) for j in range(5, r-1)}
    U, Z, W = u[5], u[6], u[7]
    q, z, t = b-a, Z-U, r-7
    g, h = min(z, U-b), min(z, U-a, b)
    assert 0 <= q <= a and U >= b and 0 <= g <= a and 2*h <= U and z <= a
    assert all(u[j+1]-u[j] >= z >= 0 for j in range(5, r-2))
    assert b-a/2 == min(c/(r-4), (c-a-(r-6)*b)/2)
    w = 23*a+3*q+3*U+3*b
    v = 23*a+3*q+4*U+2*b-a/2
    five = 2*U+3*Z+10*a+10*b+(r-8)*z
    six = 6*U+20*a
    no = six+3*a+min(3*q, a)
    several = 7*U+20*a
    large = 7*Z+20*a+min(Z, (r-8)*z)
    big = 8*W+16*a
    if r == 9:
        e = (d/4-U) if shift else F(0)
        assert 0 <= e <= q and 2*e <= b
        assert 2*min(b, U+e-a) <= U+e
        mx0 = min(w+3*e+2*(U+e-b), v+4*e+U+e-b+min(b, U+e-a))
        mx1 = min(w, v+e, min(w, v)+q-3*e)+z+g
        mx2 = min(w, v)+2*z-3*e
        many = six+min(3*a, 2*a+4*q)+min(z+3*e, 2*z-4*e, 3*z-3*e)
        few = six+min(a+5*q, 10*q)+3*z-3*e
        seven = several+min(min(2*a, a+6*q, 10*q)+min(7*e, z-6*e, 2*z-6*e),
                            a+3*z-5*e)
        return 9*min(mx0, mx1, mx2, five, no+6*e, many, few, seven, large, big)

    mx = min(w+2*g+(t-2)*h, v+g+(t-1)*h)
    changed = five+a-q
    wide = six+min(3*a+2*z, 2*a+4*q+5*z, a+5*q+5*z)
    e = min(2, r-9)
    sink = six+min(3*a+e*z, 2*a+4*q+e*z, a+5*q+3*z, 10*q+3*z)
    seven = several+min(2*a, a+6*q, a+3*z, 10*q)
    high = min(mx, changed, no, wide, seven, large, big)
    weak = min(high, sink)
    least = min(weak, five)
    # A large image, or an overlap that forces one or two 24-position indices.
    if r == 10:
        A, B = (d-p)/(r-5), (c-p)/(r-4)
        j = A/(r-6)
        assert A >= B
        count = 46*p+r*min(3*A+6*B+t*min(j, A-B, B), 6*A, 5*A+(r-5)*j)
        count = min(count, big+(r-1)*weak, 2*big+(r-2)*least)
    else:
        count = 45*p
    uncovered = min(several+3*a, six+3*a+(r-7)*z, large, big)
    exact = 7*(weak if r == 12 else uncovered)+(r-7)*least
    cross = six+4*z+min(3*a, 2*a+4*q, a+5*q, 10*q)
    return min(count, exact, 4*high+(r-4)*weak, r*min(high, max(sink, cross)))


def free(p, c, d):
    return 10*c+15*p+min(5*c+20*p, 6*c+20*p, 7*d+20*p, 8*d+16*p)


@cache
def inner(m, r):
    """Replacement for the projected base price before deletion increments."""
    old = base(m, r)
    if not (13 <= m <= 26 and 9 <= r <= 12):
        return old
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    return max(old, min(free(p, c, d), base(m, r-1), local(r, p, c, d, True)))


if __name__ == '__main__':
    tournament_check()
    one = F(1)
    unit = min(free(one, one, one), 50, local(9, one, one, one, False))
    assert unit > 46
    print('nine-index unit lower bound', unit)
    print('m L9 L10 L11 L12 | gains in m times price')
    for m in range(13, 27):
        prices = [inner(m, r) for r in range(9, 13)]
        gains = [m*(v-base(m, r)) for r, v in enumerate(prices, 9)]
        print(m, *prices, '|', *gains)
