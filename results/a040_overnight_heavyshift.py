"""Price or six targets on nine indices. Python 3.12.4."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations

import a040_overnight_heavyplus as base
from a040_overnight_nine49 import RATES


@cache
def shifted():
    """Scaled rate certificate for M=49,50, without a free set or compression."""
    a, b, U, Z, W = 600, 792, 1095, 1460, 1890
    H, J = min(RATES), RATES[-1]
    assert (H, J) == (20643, 25920)
    low = min(7*Z+23*a, 4*Z+2*W+25*a)
    costs = [5*low+4*H]
    other = min(RATES[4:6])
    assert other >= H
    costs.append(J+4*other+4*H)
    w = 23*a+3*(b-a)+3*U+3*b
    v = 23*a+3*(b-a)+4*U+2*b-a//2

    def exact(t):
        start = min(w, v, 10*(a+b)+5*U, 6*U+20*a)
        return max(H, start+t*(W-U))

    for x in range(1, 5):
        for y in range(1, 5):
            if x+y >= 5:
                costs.append(J+x*exact(y+1)+y*exact(x+1)+(8-x-y)*other)
    return min(costs)


@cache
def free():
    """Undersized positions in two disjoint lists of 25 rows."""
    triangles = [0]*11
    for mask in range(1 << 10):
        edges = {p for j, p in enumerate(combinations(range(5), 2)) if mask >> j & 1}
        count = sum(set(combinations(t, 2)) <= edges for t in combinations(range(5), 3))
        triangles[len(edges)] = max(triangles[len(edges)], count)
    return min(b+t+u+v for b in range(6) for t in range(11)
               for u in range(6, 11) for v in range(4, 11)
               if b+t+triangles[t] >= 13 or b+t+triangles[t]+u+v >= 19)


def rates(m):
    """Excess above 51p in units of g."""
    A, B = F(m-4, 2*(m-5)), F(1, 5)
    S = min(6*A, 11*A/3+6*B)
    p = m-4
    small = min((M-51)*p+i+4*A*j for M in (49, 50)
                for i in range(M+1) for j in range(M+1-i)
                if 3600*M+360*i+780*j >= shifted())
    tiny = min(4*A+6*B, 7*A, 19*A/3)
    raw = min(p+9*S, 16*A+8*S, 32*A/3+8*S, 10*A+tiny+7*S,
              22*A/3+9*B+8*S)
    assert 28*A/3+3*B >= 10*A
    large = min(i+4*A*j for i in range(52) for j in range(52-i)
                if i+4*A*j >= raw)
    return small, large, min(35, 15+free(), 15+9+10, p+15+10)


@cache
def price(m):
    """Price threshold in the alternatives at 17..21."""
    assert 17 <= m <= 21
    p = F(1, m-3)
    return 51*p+min(rates(m))*p/(m-4)


@cache
def bounds(m, e, G):
    """Delta floors at X=0, unconditionally and below price(m)."""
    assert 17 <= m <= 21
    unconditional, low_price = base.bounds(m, e, G)
    if (m, e) in ((19, 9), (20, 9), (19, 10)) and G >= 18-e:
        goal = {(19, 9): 24, (20, 9): 25, (19, 10): 22}[m, e]
        rows = [(d, s) for d, s in base.profiles(m, e) if d < goal]
        seq = base.envelope(rows)
        if e == 9:
            assert seq[1] <= 5 and seq[2] <= 4 and 18-sum(seq[:2]) > 5
        else:
            assert seq[1] <= 4
            assert base.bounds(m, e, 7)[0] >= goal
        assert base.required(m, e, seq, 14-e) >= goal
        low_price = max(low_price, goal)
    return unconditional, low_price


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print("Minimum shifted payment", shifted())
    print("Minimum free-list gains", free())
    print("m, small, large, free in g over 51p, price, Delta at (9,9),(10,8),(11,7)")
    for m in range(17, 22):
        x = rates(m)
        print(m, *x, price(m), *(bounds(m, e, 18-e) for e in range(9, 12)))
        assert min(x) >= [31, 31, 30, 29, 22][m-17]
