"""Single outside position at nine incidents. Reproduce with Python 3.12.4."""
from itertools import combinations_with_replacement
from math import comb

from a040_overnight_delete import pressure


def cuts(s):
    def sets(n):
        return sum(comb(n, j) for j in range(2, n+1))
    for u, x in enumerate(s):
        if x+u > 4:
            continue
        rest = s[u:]
        A = min(9, sum(rest)-max(0, rest.count(1)-4), sum(9-j for j in s[:u]))
        B = sum(sets(j+u) for j in rest if j > 1)+int(1 in rest)*sets(u+1)
        F = sum(sets(j) for j in rest)
        yield u, 2*len(rest)+1-A, B, F


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    total = 0
    survivors = []
    for s in combinations_with_replacement(range(8, 0, -1), 8):
        if sum(s) > 16:
            continue
        total += 1
        rows = list(cuts(s))
        ok = all(N <= min(B, F+1) for _, N, B, F in rows)
        p = pressure(7, 9, s)
        assert ok == (p is not None and p[0] <= 1)
        if ok:
            survivors.append(s)
    print("profiles", total, "remaining", survivors)
    assert survivors == [(4, 3, 3, 2, 1, 1, 1, 1)]
    print("u demand arbitrary listed")
    for row in cuts(survivors[0]):
        print(*row)
