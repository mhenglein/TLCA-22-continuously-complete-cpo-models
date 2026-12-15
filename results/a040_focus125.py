"""Exact additional comparisons for A040 at 125 values on 13 or 14 labels.

Run with Python 3.12 and assertions enabled. The input is the published
relaxation in cross125, not an enumeration of rank-seven assignments.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import ceil

from a040_overnight_cross125 import adjusted, local, nonreciprocal


def singleton_cost(k):
    """Count masks directly. Tail of degree caps vs least k mask weights."""
    masks = [s for s in range(32) if s.bit_count() <= 3]
    need = [sum(sorted((s >> t).bit_count() for s in masks)[:k]) for t in range(5)]
    cap = [0]+[sum(s & ((1 << (a-1))-1) == (1 << (a-1))-1
                   for s in masks) for a in range(1, 7)]
    assert cap[1:] == [26, 11, 4, 1, 0, 0]
    return min(sum(Q(6-a, a) for a in sizes)
               for sizes in combinations_with_replacement(range(1, 7), 5)
               if all(sum(cap[a] for a in sizes[t:]) >= need[t] for t in range(5)))


def reciprocal(m, active, inactive):
    peer = [adjusted(m, z, False)/Q(10) for z in inactive]
    opposite = [adjusted(m, z, True)/Q(10) for z in active if z.r-z.t >= 5]
    print(m, "reciprocal peer floors, inactive and reciprocal", min(peer), min(opposite))
    assert min(peer) >= -5
    if m == 14:
        assert min(opposite) >= -5
        assert singleton_cost(16)+2*(16-6)-25 == 2
        return

    assert min(opposite) >= -Q(11, 2)
    assert singleton_cost(17)+3+2*(14-6)-5*Q(11, 2) > 0
    cheap = set()
    for z, cost in zip(inactive, peer):
        if cost < -Q(7, 2):
            cheap.add(tuple(z))
    assert cheap == {(9, 5, 5, 3, 3, 2, 9, -50, 8),
                     (9, 5, 5, 3, 3, 2, 9, -40, 9)}
    # Each triple can pay two peer positions at most. Five different
    # singleton entries at the opposite centre have already been priced.
    correction = min(b+Q(3, 2)*(5-a-b)+max(0, ceil(Q(4*a+3*b, 2))-5)
                     for a in range(6) for b in range(6-a))
    gap = singleton_cost(14)+2*(14-6)-25+correction
    print("  cheap profiles", len(cheap), "correction", correction, "gap", gap)
    assert gap == 1


def triple_test(active, inactive):
    triples = [i for i in range(32) if i.bit_count() == 3]
    minima = [min(sum(any(x & t == x for t in family) for x in range(1, 32))
                  for family in combinations(triples, count)) for count in range(6)]
    print("14 subindices required by zero to five triples", *minima)
    assert minima == [0, 7, 11, 13, 14, 18]
    for z in active+inactive:
        assert z.s < minima[5]
        c = max(i for i, n in enumerate(minima) if n <= z.s)
        assert nonreciprocal(14, z)/Q(10) >= -9+Q(8, 3)*max(0, c-1)
    assert 2*(16+6-1)-54+Q(8, 3)*(12-6) == 4
    assert min(nonreciprocal(14, z)/Q(10) for z in inactive) == -Q(17, 3)


def admissible(m, excess, z):
    """Use only necessary conditions at inactive marks. No tests on the
    private data of the relaxed high-charge row (b = 0)."""
    if not z.b:
        return True
    n = z.r-z.t-excess
    c = m-z.r-5+z.p-1-(z.t >= 2)
    if c == 0 and n >= 2:
        return False
    if c == 1 and n > 6:
        return False
    if m == 13 and excess < 2 and (z.r, z.t, z.p, z.h) == (9, 1, 4, 0):
        return False
    if m == 14 and n >= 2 and z.r == 8 and z.t >= 3 and z.b < 3:
        return False
    return True


def classes(m, inactive):
    assert min(nonreciprocal(m, z) for z in inactive) >= (-50 if m == 13 else -Q(170, 3))
    for excess in range(3):
        # Each class stores the two lower bounds in units of one omission.
        floors = {}
        for z in inactive:
            if not admissible(m, excess, z):
                continue
            # Relaxed rows have no p data. Only their physical size cap applies.
            c = m-z.r-5+z.p-1-(z.t >= 2) if z.b else m-z.r-1
            entire = nonreciprocal(m, z)/Q(10)
            large = entire if c >= 2 else Q(z.load, 10)
            tag = min(c, 2)
            assert tag >= 0
            old = floors.get(tag, (100, 100))
            floors[tag] = (min(old[0], entire), min(old[1], large))
        if m == 14:
            floors[3] = (Q(-2), Q(-2))  # active targets after the two reductions
        k = 2*m-12+excess
        def score(six):
            return max(2*(k-offset)+sum(floors[v][j] for v in six)
                       for j, offset in enumerate([1, 6]))
        best = min(score(six) for six in combinations_with_replacement(floors, 6))
        print(m, "excess", excess, "floor pairs",
              " ".join(f"{t}:({a},{b})" for t, (a, b) in sorted(floors.items())),
              "minimum", best)
        assert best > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("Singleton minima at 14, 16, 17", *(singleton_cost(k) for k in (14, 16, 17)))
    for m in (13, 14):
        a, b = list(local(m, True)), list(local(m, False))
        print(m, "input rows", len(a), len(b))
        reciprocal(m, a, b)
        if m == 14:
            triple_test(a, b)
        classes(m, b)
