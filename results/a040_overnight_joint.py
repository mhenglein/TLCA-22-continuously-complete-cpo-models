"""Eight-cover omissions and simultaneous labels. Python 3.12.4."""

from functools import cache
from itertools import combinations_with_replacement
from math import comb

from a040_overnight_delete import partitions, pressure
from a040_overnight_heavy import POSITIONS, witness_pairs
from a040_overnight_private import width
from a040_overnight_unitcut import allowed


USED = {**POSITIONS, 20: 52, 21: 52, 22: 53, 23: 53}


@cache
def choices(m, e, seq):
    """Options at one accessible label, grouped by its allowance."""
    groups = {}
    for r in range(7, m):
        c = 124-25-2*m-e-USED[r]
        if c < 0:
            continue
        raw = groups.setdefault(c, set())
        for j in (r-1, r):
            for size in range(2, min(m-7, m+1-r, m-j)+1):
                D = m-size-j
                for v in range(min(7, D)+1):
                    t = j-7+v
                    if not 0 <= t <= len(seq):
                        continue
                    free = width(v+int(j == r))
                    bound = 7-v if v or j == r else 0
                    if t:
                        bound = min(bound, max(0, seq[t-1]-1-int(j < r)))
                    raw.add((m-7-size, D, max(0, j-free-bound), j-free-7))
    result = {}
    for c, raw in groups.items():
        best = []
        for a, b, x, y in sorted(raw):
            if not any(d >= b and u <= x and v <= y for _, d, u, v in best):
                best.append((a, b, x, y))
        result[c] = tuple(best)
    return tuple(sorted(result.items()))


@cache
def one(options, others):
    for cost, D, lower, step in options:
        O = lower
        while sum(c <= O-2 for c in others) <= D:
            need = step+sum(c <= O-1 for c in others)
            if need <= O:
                return cost
            O = need
    return 1000


@cache
def accessible(groups, a):
    options = dict(groups)
    best = 1000
    for counts in combinations_with_replacement(options, a):
        value = 0
        for c in set(counts):
            i = counts.index(c)
            value += counts.count(c)*one(options[c], counts[:i]+counts[i+1:])
            if value >= best:
                break
        else:
            best = value
    return best


@cache
def bound(m, e, seq, G):
    q = e-8
    alpha, beta = seq.count(7), seq.count(6)
    best = 1000
    for b in range(9 if q else 1):
        if q == 1 and b < 8-G:
            continue
        for h in range(int(not q and alpha > 0), min(alpha, 8-b)+1):
            if q >= 2 and b+h < 8-G:
                continue
            for k in range(9-b-h):
                a = 8-b-h-k
                W = witness_pairs(q, b)+comb(k, 2)
                if W > beta:
                    continue
                H = accessible(choices(m, e, seq), a)
                best = min(best, H+(7-a)*h+(6-a)*W)
    return best


@cache
def joint(m, e, G, d=0):
    """Unrestricted lift count, budget 124, deficit lower bound."""
    assert 14 <= m <= 24 and 8 <= e < m and 0 <= G <= e
    t = m-9
    best = e*t+1
    for alpha in range(t+1):
        if e == 8 and alpha > t-d:
            continue
        for beta in range(t+1-alpha):
            floor = t+6*alpha+5*beta
            if floor >= best:
                break
            seq = (7,)*alpha+(6,)*beta+(5,)*(t-alpha-beta)
            best = min(best, max(floor, bound(m, e, seq, G)))
    return best


@cache
def exact(m, clean, d=0):
    """Budget 124, r=e=8, exact sorted lists at small m."""
    assert m in (14, 15, 16)
    t = m-9
    for delta in range(joint(m, 8, 8, d), 7*t+1):
        for seq in partitions(delta, t, 7):
            if seq.count(7) > t-d:
                continue
            p = pressure(7, 8, seq)
            if p is None or clean and (p[0] or not allowed(seq)):
                continue
            if bound(m, 8, seq, 8) <= delta:
                return delta
    return 8*t+1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print('m, unrestricted Delta for e from 8 through m-1')
    for m in range(14, 25):
        print(m, *(joint(m, e, e) for e in range(8, m)))
    print('m, e=8 refinements at arbitrary X and X=0')
    for m in (14, 15, 16):
        print(m, exact(m, False), exact(m, True))
    print('m then e=9,10,11 with G=6,5,4')
    for m in range(14, 23):
        print(m, *(joint(m, e, 15-e) for e in (9, 10, 11)))
