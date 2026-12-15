"""Checks for notes/2026-12-15-a040-twocut.md. Python 3.12.4."""

from itertools import combinations, combinations_with_replacement
from math import comb


def deficit(m, r):
    """Use only with X=0 and an extra containing at least two chosen labels."""
    t = m-1-r
    assert r >= 7 and t >= 5
    return m+int(t >= 7)


def checks():
    for a in range(2, 34):
        assert min(b+comb(a-b, 2) for b in range(a+1)) == a-1
    print("Witness minima checked at sizes 2 through 33")
    for r in range(7, 34):
        for w in range(2, 34):
            if (r-3)*w <= r+1:
                assert (r, w) == (7, 2) and (r-3)*w == r+1
    print("Only two small supports at r=7 survive the first comparison")

    for t in (5, 6, 7):
        # The checks at 7 use the least possible number of units for t >= 7.
        allowance = deficit(t+1+9, 9)-1-t-(9-3)
        assert allowance == 3+int(t >= 7)
        checked = 0
        for u in range(allowance+1):
            v = t-1-u
            for costs in combinations_with_replacement(range(2, 6), u):
                if sum(costs)-u > allowance:
                    continue
                for a in range(3):
                    for size in range(u+1):
                        q = size+a
                        if q < 5:
                            continue
                        j = q-4
                        for chosen in combinations(range(u), size):
                            assert sum(costs[i] == 2 for i in chosen) >= j
                            assert 2+u-size <= 4 and 5+u-q <= 4
                            assert 1 <= j <= v and v+3*j < 2*(v+j)+1
                            checked += 1
        print("t, surplus allowance, failed first-cut profiles", t, allowance, checked)
    print("At r=9, t=5..10", *(deficit(10+t, 9) for t in range(5, 11)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    checks()
