"""Rational certificate for the rank-seven omission argument. No solver."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb


def inner(r, p, c, d):
    """C028 inner table, with minimum over all admissible rows."""
    alpha, gamma = p / (r - 3), c / (r - 4)

    def discount(j):
        return min(d / (r-j), (d - alpha - (r-j-2)*gamma) / 2)

    u, z = discount(5), discount(6)
    assert z >= u >= gamma >= alpha
    diff = gamma - alpha
    return r * min(23*alpha + min(3*u + 3*gamma, 4*u + 2*gamma - alpha/2),
                   2*u + 3*z + 10*alpha + 10*min(gamma, 2*alpha),
                   6*u + 20*alpha + min(2*alpha, alpha + 5*diff, 6*diff),
                   7*u + 20*alpha, 7*z + 17*alpha)


def used(r):
    """Minimum used middle positions, via the rank-six projection."""
    return {6: 56, 7: 57, 8: 56, 9: 54}.get(r, 62-r)


def prices(m):
    """Independent transcription of C028, sections 3 and 4."""
    p, c, d = (F(1, m-j) for j in (3, 4, 5))
    a = {r: min(F(1, m+1-r), (1-p-(m-1-r)*d)/2) for r in range(6, m)}
    assert list(a.values()) == sorted(a.values())
    u, t = a[7], a[8]
    common = 15*c + 35*p
    small = min(6*d + common + 7*p,
                4*t + 2*u + 18*d + 14*c + 18*p,
                7*u + common + min(3*c, 18*(d-c)+17*(c-p), p+9*(d-p),
                                   2*p+8*(d-c), 3*p),
                common + min(8*u+2*p, 8*u+10*(d-p), 5*u+3*t+p))
    restricted = {}
    general = {7: 7*u+common+3*c}  # Only used if r=7 has no sink.
    for r in range(8, m):
        incident = r*a[r]
        if r <= 11:
            restricted[r] = incident + inner(r, p, c, d)
            free = min(5*c+20*p, 6*c+20*p, 7*d+17*p) if r == 8 else min(5*c+20*p, 6*c+18*p)
            general[r] = min(restricted[r], incident + 10*c + 15*p + free)
        else:
            general[r] = restricted[r] = incident + max(0, 62-2*r)*p
    return a, min(small, *general.values()), general, restricted


def allowable(m, budget, peak, r):
    """Return possible numbers of saturated high and low private labels."""
    for high in range(r+1):
        # At a high label omit the other private singletons, then all pairs
        # avoiding that label with at least one high endpoint.
        if high and used(r) + r-1 + comb(r-1, 2) - comb(r-high, 2) > budget:
            continue
        if high == r:
            yield high, 0
            continue
        other = r-1 + comb(r-1, 2) - comb(r-1-high, 2)
        if used(peak) + other > budget:
            continue
        yield high, 0
        if r == 8:
            continue
        for low in range(1, r-high+1):
            # Every low-low pair has trace of size at most r-6.
            rows = ceil(F(comb(low, 2), comb(r-6, 2)))
            if low * (budget - used(r-1) - other) >= rows * max(0, low-(r-6)):
                yield high, low


def solve(m, n=111):
    budget = n - 2*m - 1
    a, least, general, restricted = prices(m)
    # Six different labels missing at least 30 middle values each.
    heavy = [r for r in range(6, m) if used(r) <= budget-30]
    assert all(r >= 8 for r in heavy)
    stage1 = min((6*general[r]+(m-6)*least-budget for r in heavy), default=None)

    # One label missing at least 29. Take account of a partner at the peak.
    stage2 = min((general[peak] - budget + (m-1)*min(
        general[r]+a[peak]-a[r] for r in range(7, peak+1))
        for peak in range(7, m) if used(peak) <= budget-29), default=None)
    assert stage1 is None or stage1 > 0
    assert stage2 is None or stage2 > 0

    def bound(peak):
        # Forward DP: after processing r, keep the cheapest prefix
        # for each possible number of labels already assigned a cover size.
        dp = {0: (F(0), ())}
        for r in range(8, peak+1):
            options = list(allowable(m, budget, peak, r))
            diff = a[r+1]-a[r] if r+1 < m else 0
            nxt = {}
            for count, (prev, path) in dp.items():
                s = max((h+l for h, l in options if l <= count), default=0)
                gain = max(a[peak]-a[r], min(a[r], (r-s)*diff))
                weight = restricted[r]+gain
                for total in ([m] if r == peak else range(count, m)):
                    cost = (prev+(total-count)*weight, path+(total-count,))
                    if total not in nxt or cost < nxt[total]:
                        nxt[total] = cost
            dp = nxt
        return dp[m][0] - budget, dp[m][1]

    stage3, profile = min(bound(peak) for peak in range(8, m))
    assert stage3 > 0
    print(m, stage1 or '-', stage2 or '-', stage3, profile)


def direct():
    one = F(1)
    assert inner(8, one, one, one) == F(237, 5)
    for r in range(8, 20):
        # Direct check of the trace counts. No DP or prices used.
        y = set(range(r))
        edges = list(combinations(y, 2))
        for t in range(r+1):
            high = set(range(t))
            traces = [{i} for i in y] + [set(e) for e in edges if high.intersection(e)]
            for i in y:
                assert sum(i not in s for s in traces) == (
                    r-1+comb(r-1, 2)-comb(r-1-t+int(i in high), 2))
    print('unit budgets at r=8', inner(8, one, one, one), 'trace counts PASS')


if __name__ == '__main__':
    direct()
    print('m, excesses for six labels / one label / private labels, minimizing profile from 8')
    for m in range(13, 20):
        solve(m)
