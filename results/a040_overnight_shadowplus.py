"""Exact controls for notes/2026-12-15-a040-shadowplus.md, Python 3.11+."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb

from a040_overnight_shadow import clique_caps, cliques, graphs


def subsets(a, sizes):
    for k in sizes:
        yield from map(frozenset, combinations(a, k))


def list_checks():
    assert [sum(comb(6-j, t) for t in range(max(0, 2-j), 5-j)) for j in range(1, 4)] == [25, 11, 4]
    masks = list(subsets(range(5), (1, 2, 3)))
    assert [sum(row >= frozenset(range(k)) for row in masks)
            for k in range(5)] == [25, 11, 4, 1, 0]
    high = frozenset(range(5))
    base = Counter()
    for h in high:
        labels = [a for a in high if a != h] + [5]
        projected = Counter((row & high) | {h} for row in subsets(labels, (1, 2, 3)))
        base |= projected
    assert sum(base.values()) == 50
    assert all(base[s] == (0, 1, 2, 2, 1, 0)[len(s)] for s in subsets(high, range(6)))
    # In the swap step the first type carries two low labels, the second
    # carries the other low label and at least four high ones.
    t = high - {0}
    low_pair = frozenset((5, 6))
    for r, s in product(subsets(t, (3,)), repeat=2):
        for u in subsets(high - r, (0, 1)):
            for v in subsets(high - s - {0}, (0, 1)):
                first = r | u | low_pair
                second = s | v | {0, 7}
                assert len(first | second) > 6
    print("Required high-trace multiplicities", *(base[frozenset(range(k))] for k in range(6)))


def graph_check():
    # Vertices 0..6 are the marked viable indices, sorted by degree.
    # The eighth is unrestricted.  The generator records neighbors of higher index.
    vertices = range(8)
    pairs = list(combinations(vertices, 2))
    small = clique_caps((3, 4))
    assert max(small[:10]) == 9 and max(small[:15]) == 25
    for e in range(10, 16):
        total = tested = 0
        best_u = best_h = 100
        for degrees in combinations_with_replacement(range(max(0, e-12), 8), 7):
            last = 2*e - sum(degrees)
            if not 0 <= last <= 7:
                continue
            full = degrees + (last,)
            delta = degrees[0]
            f = sum(comb(delta, j) for j in (1, 2, 3))
            for masks in graphs(full):
                total += 1
                bound = max(35-cliques(masks), e-3, e+8-f)
                if bound >= 25:
                    continue
                adj = [set() for _ in vertices]
                for i, j in pairs:
                    if masks[i] >> j & 1:
                        adj[i].add(j)
                        adj[j].add(i)
                assert tuple(map(len, adj)) == full
                allowed = []
                for x in range(7):
                    allowed.append([(i, j) for i, j in pairs if x not in (i, j)
                                    and len(adj[i] - {x}) + len(adj[j] - {x})
                                    - (i in adj[j]) <= 2])
                forced = sum(not choices for choices in allowed)
                exact = 28-comb(8-forced, 2)
                if 2*exact-15 >= 25:
                    continue
                tested += 1

                permitted = []
                for k in (3, 4):
                    for s in combinations(vertices, k):
                        if not all(j in adj[i] for i, j in combinations(s, 2)):
                            continue
                        failures = sum(1 << x for x, choices in enumerate(allowed)
                                       if (k == 4 or x not in s)
                                       and not any(i not in s and j not in s for i, j in choices))
                        permitted.append((k, failures))
                must = sum(1 << x for x, t in enumerate(allowed) if not t)
                for omit in subsets([x for x in range(7) if allowed[x]], range(4-forced)):
                    absent = must | sum(1 << x for x in omit)
                    reserved = 28-comb(8-absent.bit_count(), 2)
                    t = q = 0
                    for k, failures in permitted:
                        if failures & ~absent:
                            continue
                        if k == 3:
                            t += 1
                        else:
                            q += 1
                    h = max(reserved, 15-q)
                    u = max(bound, 2*h-15, 35-t-q)
                    assert u >= 19
                    best_u = min(best_u, u)
                    if u < 25:
                        assert h >= 10
                        best_h = min(best_h, h)
        print("Edges, graphs, tested, least U bound, least H bound at U<25",
              e, total, tested, best_u, best_h)


def one_extra():
    # Ignore edges outside triangles involving lows.  Each low in one of
    # these triangles can be used as a defect only by a triangle neighbor.
    high = set(range(4))
    low = set(range(4, 8))
    possible = [t for t in subsets(range(8), (3,)) if t & low]
    count = 0
    for t, u in combinations(possible, 2):
        if t & u & low:
            continue
        count += 1
        usable = [sum(y != x and all(y not in v or x in v for v in (t, u))
                      for y in low) for x in high | low]
        assert sum(n < 2 for n in usable) >= 2
    print("Pairs of candidate triangles involving distinct lows", count)
    for h in range(4):
        assert comb(h, 3)+(8-h)//(3-min(2, h)) <= 6


def prices():
    for m in range(10, 34):
        ratio = m-4
        eta = Fraction(2, m-5)
        least = min(29+14*eta, ratio+19+10*eta, 2*ratio+min(10, 9+7*eta), 3*ratio)
        if 14 <= m <= 19:
            print("m, guaranteed gain beyond p in units of g", m, least)
        if m >= 15:
            assert least == 29+14*eta
        assert 19+10*eta <= 25


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    list_checks()
    one_extra()
    graph_check()
    prices()
