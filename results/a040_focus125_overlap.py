"""Total repeated occurrences at rank seven. Run in Python 3.12, assertions on."""
from fractions import Fraction as F
from math import ceil

from a040_overnight_free import gain
from a040_overnight_outer126 import LIFTS
from a040_overnight_triangledelete import levels


def lifts(m, r):
    p, c = F(1, m-3), F(1, m-4)
    if r == 7:
        return 19*c + 41*p
    if r == 8:
        return 15*c + 36*p + gain(m)*(c-p)
    if r == 9 and 13 <= m <= 24:
        return 51*p
    return LIFTS.get(r, max(0, 62-2*r))*p


def price(m, q, s):
    assert 2 <= q <= s
    return (1 - F(s-q, m-5) - (q == 2)*F(1, m-3))/q


def scores(m, r, theta):
    """Minimize separately at each physical size, then add one incident at a time."""
    t = m-1-r
    b = t+2
    base = 1 + 2*m + m*lifts(m, r) - theta*(m-1)
    fees = [min(m*price(m, q, s)+theta*(q-1) for q in range(2, s+1))
            for s in range(b, 1, -1)]
    requirements = {}
    for e in range(r, m):
        cases = levels(r, e, t, e) if r <= 9 and e <= r+1 else [(0, 0)]
        requirements[e] = {(t+D, x) for D, x, *_ in cases}
    top = max(d for options in requirements.values() for d, _ in options)
    # dp[d] is the least charge at a total deficit of AT LEAST d.
    dp = [F(0)]
    for e in range(1, m):
        dp = [min(cost+dp[max(0, d-j)] for j, cost in enumerate(fees)
                  if d-j < len(dp)) for d in range(min(top, e*t)+1)]
        for d, x in requirements.get(e, ()):
            if d < len(dp):
                yield base + F(m*x, m-3) + dp[d], r, e, d, x


def check():
    # Published, precomputed price input at nine. Only use the weaker 51p.
    from pathlib import Path
    table = Path(__file__).with_name("a040_overnight_nineplus.txt")
    data = [line.split() for line in table.read_text().splitlines()]
    rows = {int(v[0]): F(v[2]) for v in data if v and v[0].isdigit()}
    assert all(rows[m] >= 51 for m in range(13, 25))
    print("m theta minimum r e deficit X minimum unordered excess")
    numerators = [0, 45, 30, 30, 30, 30, 30, 25, 25, 20, 20, 15, 15, 15, 10, 5, 5]
    for m, n in enumerate(numerators, 11):
        theta = F(n, 100)
        row = min(v for r in range(7, m) for v in scores(m, r, theta))
        assert row[0] > 125
        need = ceil(m*(row[0]-125)/(2*theta)) if n else "excluded"
        print(m, theta, *row, need)

    # An actual choice of numbers in this relaxation, without a lifting claim.
    positions = [(4, 4)]*3 + [(4, 7)] + [(2, 8)]*4
    assert (7, 0, 13, 0) in levels(8, 8, 6, 8)
    assert sum(8-s for q, s in positions) == 6+7
    assert sum(q-1 for q, s in positions)-14 == 2
    score = 31 + 15*(lifts(15, 8)+sum(price(15, q, s) for q, s in positions))
    assert score == F(10995, 88) < 125
    print("15 unadjusted example", score)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    check()
