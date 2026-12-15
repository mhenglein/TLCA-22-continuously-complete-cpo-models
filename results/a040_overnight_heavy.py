"""Deficit comparison for notes/2026-12-15-a040-heavy.md. Python 3.12.4."""

from functools import cache
from itertools import combinations_with_replacement
from math import comb


# Minimum used positions, including the cover, indexed by its size.
POSITIONS = dict(enumerate((67, 60, 58, 57, 56, 52, 51, 51, 50, 50, 51, 51, 51), 7))


@cache
def accessible(n, m, e, L):
    """First comparison, minimum total deficit on a accessible members."""
    budget = n-25-2*m-e
    choices = {}
    for r in range(7, m):
        c = budget-POSITIONS[r]
        if c < 0:
            continue
        for s in range(2, min(m-7, m+1-r)+1):
            for j in (r-1, r):
                D = m-s-j
                if D < 0:
                    continue
                w = min(7, D)
                listed = 7-w+sum(comb(w+1, b) for b in (2, 3, 4))
                if j == r-1:
                    listed = min(listed, L)
                O = max(0, j-listed)
                choices.setdefault(c, set()).add((s, D, O))

    options = {c: sorted(v, reverse=True) for c, v in choices.items()}
    floors = []
    for a in range(9):
        best = None
        for counts in combinations_with_replacement(options, a):
            total = 0
            for c in set(counts):
                for s, D, O in options[c]:
                    others = sum(x <= O-2 for x in counts) - int(c <= O-2)
                    if others <= D:
                        total += counts.count(c)*(m-7-s)
                        break
                else:
                    break
            else:
                if best is None or total < best:
                    best = total
        floors.append(best)
    return tuple(floors)


def witness_pairs(q, b):
    if q <= 1:
        return comb(b, 2)
    v, rem = divmod(b, q)
    return (q-rem)*comb(v, 2) + rem*comb(v+1, 2)


@cache
def heavy(n, m, e, G, d, L=5):
    """Lower bound for Delta at an eight-cover with at most 50+L lifts.

    G may be an upper bound on the number of good positions, d a lower
    bound on the number of repeated partners. Use G=e, d=0 if unknown.
    """
    assert 122 <= n <= 124 and 15 <= m <= 20 and 8 <= e < m
    assert 0 <= G <= e and 0 <= d < m and 2 <= L <= 35
    q, t = e-8, m-9
    cost = accessible(n, m, e, L)
    best = None
    for b in range(9 if q else 1):
        for h in range(9-b):
            if q == 0 and h > t-d:
                continue
            if q == 1 and b < 8-G:
                continue
            if q >= 2 and b+h < 8-G:
                continue
            for k in range(9-b-h):
                a = 8-b-h-k
                w = witness_pairs(q, b)+comb(k, 2)
                if h+w > t or cost[a] is None:
                    continue
                value = max(t+6*h+5*w, cost[a]+(7-a)*h+(6-a)*w)
                if best is None or value < best:
                    best = value
    # One beyond the entire possible deficit denotes an impossible profile.
    return e*t+1 if best is None else best


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("n m then uniform Delta floors for e=8,...,m-1 with L<=5")
    for n in range(122, 125):
        for m in range(15, 19):
            print(n, m, *(heavy(n, m, e, e, 0) for e in range(8, m)))
    print("n m then uniform Delta floors for e=8,...,m-1 at arbitrary lift count")
    for n in range(122, 125):
        for m in range(15, 19):
            print(n, m, *(heavy(n, m, e, e, 0, 35) for e in range(8, m)))
    print("n=122 at m=16,17. Columns m e L, accessible floors for a=0,...,8, uniform Delta")
    for m in (16, 17):
        for e in (8, 9, 10):
            for L in range(2, 6):
                print(m, e, L, *accessible(122, m, e, L), heavy(122, m, e, e, 0, L))
    assert [heavy(122, 16, e, e, 0) for e in (8, 9)] == [23, 24]
    assert [heavy(122, 17, e, e, 0) for e in (8, 9)] == [33, 28]
