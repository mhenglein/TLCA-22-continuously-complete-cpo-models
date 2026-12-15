"""Independent private representatives at an eight-cover. Python 3.12.4."""

from functools import cache
from itertools import combinations_with_replacement
from math import comb

from a040_overnight_heavy import POSITIONS, witness_pairs


@cache
def width(n):
    return max(comb(n, b) for b in (2, 3, 4))


def maximum(s, j, D, full):
    """Upper bound on listed incidents for j=r (full) or j=r-1."""
    best = -1
    for v in range(min(7, D)+1):
        t = j-7+v
        if not 0 <= t <= len(s):
            continue
        a = 7-v
        if t:
            a = min(a, max(0, s[t-1]-1-int(not full)))
        if not full and not v:
            a = 0
        best = max(best, a+width(v+int(full)))
    return best


@cache
def accessible(n, m, e, L, s):
    """Minimize the accessible deficits against all omission allowances."""
    choices = {}
    for r in range(7, m):
        c = n-25-2*m-e-POSITIONS[r]
        if c < 0:
            continue
        for size in range(2, min(m-7, m+1-r)+1):
            for j in (r-1, r):
                D = m-size-j
                if D < 0:
                    continue
                b = maximum(s, j, D, j == r)
                if b < 0:
                    continue
                if j == r-1:
                    b = min(b, L)
                O = max(0, j-b)
                choices.setdefault(c, set()).add((size, D, O))

    options = {c: sorted(v, reverse=True) for c, v in choices.items()}
    floors = []
    for a in range(9):
        best = 1000
        for counts in combinations_with_replacement(options, a):
            total = 0
            for c in set(counts):
                for size, D, O in options[c]:
                    others = sum(x <= O-2 for x in counts) - int(c <= O-2)
                    if others <= D:
                        total += counts.count(c)*(m-7-size)
                        break
                else:
                    break
            else:
                best = min(best, total)
        floors.append(best)
    return tuple(floors)


@cache
def forced(n, m, e, G, d, L=37):
    """Minimum Delta, at most 50+L lifts. G upper, d lower bounds."""
    assert 123 <= n <= 124 and 14 <= m <= 20 and 8 <= e < m and 2 <= L <= 37
    assert 0 <= G <= e and 0 <= d < m
    q, t = e-8, m-9
    best = e*t+1
    for alpha in range(t+1):
        if not q and alpha > t-d:
            continue
        for beta in range(t+1-alpha):
            floor = t+6*alpha+5*beta
            if floor >= best:
                break
            s = (7,)*alpha+(6,)*beta+(5,)*(t-alpha-beta)
            H = accessible(n, m, e, L, s)
            for b in range(9 if q else 1):
                if q == 1 and b < 8-G:
                    continue
                for h in range(min(alpha, 8-b)+1):
                    if q >= 2 and b+h < 8-G:
                        continue
                    for k in range(9-b-h):
                        a = 8-b-h-k
                        W = witness_pairs(q, b)+comb(k, 2)
                        if W > beta:
                            continue
                        value = max(floor, H[a]+(7-a)*h+(6-a)*W)
                        best = min(best, value)
    return best


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    print('n m then Delta for e=8 through m-1, no lift restriction')
    for n in (123, 124):
        for m in range(14, 21):
            print(n, m, *(forced(n, m, e, e, 0) for e in range(8, m)))
    print('n=123 m=15 e=8 unrestricted, alpha beta then H for a=0 through 8')
    for alpha, beta in ((0, 0), (0, 1), (1, 0), (0, 2)):
        s = (7,)*alpha+(6,)*beta+(5,)*(6-alpha-beta)
        print(alpha, beta, *accessible(123, 15, 8, 37, s))
    assert forced(123, 15, 8, 8, 0) >= 16
