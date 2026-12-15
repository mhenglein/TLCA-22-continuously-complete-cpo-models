"""Support bounds in notes/2026-12-15-a040-support.md. Python 3.12.4."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb

from a040_overnight_matching import limit


# Maximal support totals at fixed vertex count, colour count, edge count.
MAXIMUM = {
    (4, 7): (28, 22, 21, 18, 15, 14, 13),
    (4, 8): (32, 25, 24, 21, 17, 16, 14),
    (4, 9): (36, 28, 27, 24, 19, 18, 15),
    (4, 10): (40, 31, 30, 27, 21, 20, 16),
    (4, 11): (44, 34, 33, 30, 23, 22, 17),
    (5, 7): (35, 29, 28, 25, 22, 21, 20, 17),
    (5, 8): (40, 33, 32, 29, 25, 24, 22, 19, 17),
    (5, 9): (45, 37, 36, 33, 28, 27, 24, 21, 19, 18),
    (5, 10): (50, 41, 40, 37, 32, 30, 26, 23, 21, 20, 20),
    (5, 11): (55, 45, 44, 41, 36, 33, 29, 26, 23, 22, 21),
    (6, 7): (42, 36, 35, 32, 29, 28, 27, 24, 22),
    (6, 8): (48, 41, 40, 37, 33, 32, 30, 27, 25, 23),
    (6, 9): (54, 46, 45, 42, 37, 36, 33, 30, 28, 27, 22),
    (6, 10): (60, 51, 50, 47, 42, 40, 36, 33, 31, 30, 30, 22),
    (6, 11): (66, 56, 55, 52, 47, 44, 40, 37, 34, 33, 32, 28),
    (7, 7): (49, 43, 42, 39, 36, 35, 34, 31, 29, 27, 25),
    (7, 8): (56, 49, 48, 45, 41, 40, 38, 35, 33, 31, 28, 27),
    (7, 9): (63, 55, 54, 51, 46, 45, 42, 39, 37, 36, 31, 30, 27),
    (7, 10): (70, 61, 60, 57, 52, 50, 46, 43, 41, 40, 40, 34, 32),
    (7, 11): (77, 67, 66, 63, 58, 55, 51, 48, 45, 44, 43, 39, 34, 31),
    (8, 7): (56, 50, 49, 46, 43, 42, 41, 38, 36, 34, 32, 30, 28, 26),
    (8, 8): (64, 57, 56, 53, 49, 48, 46, 43, 41, 39, 36, 35, 32, 30, 28),
    (8, 9): (72, 64, 63, 60, 55, 54, 51, 48, 46, 45, 40, 39, 36, 35, 32, 30),
    (8, 10): (80, 71, 70, 67, 62, 60, 56, 53, 51, 50, 50, 44, 42, 38, 37, 35, 32),
    (8, 11): (88, 78, 77, 74, 69, 66, 62, 59, 56, 55, 54, 50, 45, 42, 40, 38, 34),
}


@cache
def capacities(d, e):
    """Pairs (t, upper bound on F) covering all possible totals t,F."""
    assert d >= 0 and e >= 7
    if d < 4:
        return tuple((t, d*(e-1)) for t in range(limit(d, e)+1))
    D, E = min(d, 8), min(e, 11)
    values = MAXIMUM[D, E]
    bounds = [max(v+w*j for j, v in enumerate(values)) for w in range(1, 16)]
    answer = []
    for t in range(limit(d, e)+1):
        cap = min((M*d*e*(d-1)-w*t*(D-1)*D*E)//(D*E*(d-1))
                  for w, M in enumerate(bounds, 1))
        answer.append((t, min(cap, d*(e-1))))
    return tuple(answer)


@cache
def subset(d, k, h, a):
    """Contribution in (2), divided by the number of a-sets."""
    assert 0 <= 2*h <= k <= d and a > 0
    if a > k:
        return F(0)
    counts = [2**x*comb(h, x)*comb(k-2*h, a-x) for x in range(min(a,h)+1)]
    value = comb(k, a)-sum(counts)
    for x in range(1, len(counts)):
        value += F(x*counts[x], d-k+x)
    return F(value, comb(d, a))


def frequency(r, e, G):
    """Effective frequency in P* and Q* only. Requires at least one extra."""
    assert 7 <= r < e and 0 <= G <= e
    if e-r == 2 and 5 <= e-G <= 6 and e <= 20:
        return 2
    return e-r+1


def same_graph(g, sig, other, other_sig):
    candidates = [[j for j, s in enumerate(other_sig) if s == a] for a in sig]
    order = sorted(range(len(g)), key=lambda x: len(candidates[x]))
    mapping = {}

    def extend(k, used):
        if k == len(g):
            return True
        i = order[k]
        for y in candidates[i]:
            if used >> y & 1:
                continue
            if any((g[i] >> a & 1) != (other[y] >> b & 1) for a,b in mapping.items()):
                continue
            mapping[i] = y
            if extend(k+1, used | (1 << y)):
                return True
            del mapping[i]
        return False

    return extend(0, 0)


@cache
def graphs(d):
    """Adjoin a maximum-degree vertex and remove isomorphic copies."""
    if d == 1:
        return [(0,)]
    groups = defaultdict(list)
    for old in graphs(d-1):
        least = max(r.bit_count() for r in old)
        for S in range(1 << (d-1)):
            if S.bit_count() < least:
                continue
            g = tuple(r | ((S >> i & 1) << (d-1)) for i,r in enumerate(old))+(S,)
            deg = tuple(r.bit_count() for r in g)
            if max(deg) > deg[-1]:
                continue
            sig = tuple((a, tuple(sorted(deg[j] for j in range(d) if r >> j & 1)))
                        for a,r in zip(deg,g))
            bucket = groups[tuple(sorted(sig))]
            if not any(same_graph(g, sig, other, osig) for other,osig in bucket):
                bucket.append((g, sig))
    return [g for bucket in groups.values() for g,_ in bucket]


def totals(g):
    """Best support totals for each of 7 through 11 colours on g."""
    d = len(g)
    edges = [(i,j) for i,j in combinations(range(d),2) if g[i] >> j & 1]
    if len(edges) > limit(d, 11):
        return
    best = defaultdict(int)
    for S in range(1 << d):
        if any((r & S).bit_count() > 1 for i,r in enumerate(g) if S >> i & 1):
            continue
        mask = sum(1 << x for x,(i,j) in enumerate(edges) if S >> i & S >> j & 1)
        best[mask] = max(best[mask], S.bit_count())
    possible = [[(b,v) for b,v in best.items() if b >> j & 1] for j in range(len(edges))]

    @cache
    def solve(left):
        if not left:
            return ((0, 0),)
        table = {}
        j = (left & -left).bit_length()-1
        for block, support in possible[j]:
            if block & ~left:
                continue
            for n, value in solve(left ^ block):
                if n < 11:
                    table[n+1] = max(table.get(n+1, 0), value+support)
        return tuple(table.items())

    values = solve((1 << len(edges))-1)
    for e in range(7, 12):
        yield e, len(edges), max((v+best[0]*(e-n) for n,v in values if n <= e), default=0)
    solve.cache_clear()


def verify_table():
    print('Vertices, colours, support maxima starting at zero edges')
    for d in range(4, 9):
        print('Graphs', d, len(graphs(d)))
        table = defaultdict(int)
        for g in graphs(d):
            for e,t,v in totals(g):
                table[e,t] = max(table[e,t], v)
        for e in range(7, 12):
            row = tuple(table[e,t] for t in range(comb(d,2)+1))
            expected = MAXIMUM[d,e]
            assert row == expected+(0,)*(len(row)-len(expected))
            print(d, e, *expected)


def triple_counts():
    for l in (5, 6):
        pairs = list(combinations(range(l),2))
        triples = [sum(1 << pairs.index(p) for p in combinations(S,2))
                   for S in combinations(range(l),3)]
        T = comb(l//2,2)+comb((l+1)//2,2)
        minima = [len(triples)]*T
        for selected in range(1 << len(pairs)):
            n = selected.bit_count()
            if n < T:
                uncovered = sum(not (selected & t) for t in triples)
                minima[n] = min(minima[n], uncovered)
        assert all(k >= 2*(T-j) for j,k in enumerate(minima))
        print('Uncovered triples', l, *minima)
    for H in range(10,22):
        b = F(1,H//2)+F(1,(H+1)//2)
        twice = 6*(F(1,3)+F(1,H-3)-b)
        single = 2*(F(1,2)+F(1,H-2)-b)
        assert twice >= single
    print('Reciprocal gains checked at H=10 through 21')


def check_subsets():
    for k in range(9):
        for h in range(k//2+1):
            for a in (1,2,3):
                for d in (k,k+2):
                    total = F(0)
                    for S in combinations(range(k), a):
                        if any(2*j in S and 2*j+1 in S for j in range(h)):
                            total += 1
                        else:
                            x = sum(j < 2*h for j in S)
                            if x:
                                total += F(x,d-k+x)
                    assert total == comb(d,a)*subset(d,k,h,a)
    print('Subset formula checked through eight vertices')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    triple_counts()
    check_subsets()
    verify_table()
