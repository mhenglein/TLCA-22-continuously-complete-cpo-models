"""Rank-seven deletion bounds for notes/2026-12-15-a040-triangledelete.md."""

from functools import cache
from itertools import combinations, product
from math import comb

from a040_overnight_delete import bounds, frontier, minimal, multi, partitions


def triangle_pressure(r, t, s):
    """At e=r+1, t-1 ordinary labels and three pair witnesses."""
    e = r+1
    assert len(s) == t-1
    x = z = 0
    for u in range(min(3, len(s))):
        if s[u]+u > 3:
            continue
        dropped = s[u:]
        ones = dropped.count(1)
        incident = min(e, 3+u*e-sum(s[:u]),
                       sum(dropped)-ones+min(ones, (t-1)//2))
        demand = 2*len(dropped)+1-incident
        common = multi(2+u)
        available = common+sum(multi(v+1+u)-common for v in dropped if v > 1)
        if demand > available:
            return None
        # All listed increasing blocks are short here, since v <= 3.
        x = max(x, demand-sum(multi(v) for v in dropped))
        z = max(z, demand)
    return x, z


@cache
def triangle(r, t):
    """Minimal (D,X,Z) bounds for the canonical two-mark case."""
    assert r >= 7 and t >= 1
    n = t-1
    stop = sum(max(0, 3-j) for j in range(n))
    rows = []
    for d in range(stop+1):
        for s in partitions(n+d, n, r):
            p = triangle_pressure(r, t, s)
            if p is not None:
                rows.append((r-3+d, *p))
        if (r-3+d, 0, 0) in rows:
            return minimal(rows)
    raise AssertionError("the list skipping every cut is missing")


@cache
def bounds_y(r, e, t, Y, G):
    """(D,X,Z) bounds. At e=r+1, Y must be the canonical choice in §1."""
    assert r >= 7 and r <= e <= r+t and 0 <= G <= e
    if not 0 <= Y <= r or G < r-Y:
        return ()
    if e == r:
        return frontier(7, e, t) if Y == 0 else ()
    if e != r+1:
        need = max(0, Y-(e-r))*(r-3)
        rows = frontier(7, e, t) if Y <= 1 else bounds(7, r, e, t)
        return minimal((max(D, need), x, z) for D, x, z in rows)
    if Y <= 1:
        return tuple((D+1-Y, x, z) for D, x, z in frontier(7, e, t))
    if Y == 2:
        return triangle(r, t)
    h = comb(Y, 2)
    return ((r*h+1-Y*Y, 0, 0),) if h <= t else ()


def forced_y(r, e, t, Y, G):
    """Required number of ordered terms with f=2 at isolated positions."""
    assert bounds_y(r, e, t, Y, G)
    return (e-G)*(e-G-1) if e == r+1 else 0


@cache
def levels(r, e, t, G):
    """Minimal (D,X,Z,N) bounds, allowing all choices of Y."""
    assert r >= 7 and r <= e <= r+t and 0 <= G <= e
    if e == r+1:
        options = range(max(0, r-G), r+1)
    elif e == r:
        options = (0,)
    else:
        # At least two extras. Y>=2 can use the old general bound.
        options = (max(2, r-G),)
    rows = []
    for Y in options:
        for D, x, z in bounds_y(r, e, t, Y, G):
            rows.append((D, x, z))
    N = (e-G)*(e-G-1) if e == r+1 else 0
    return tuple((*row, N) for row in minimal(rows))


def choose(vertices, size):
    return tuple(frozenset(group) for group in combinations(vertices, size))


def support_check():
    """All singleton and pair supports at e=5, with arbitrary larger supports."""
    vertices = frozenset(range(5))
    pairs = choose(vertices, 2)
    candidates = choose(vertices, 1)+pairs
    checked = 0
    for n in range(len(candidates)+1):
        for subfamily in combinations(candidates, n):
            if not all(any(S <= pair for S in subfamily) for pair in pairs):
                continue
            redundant = frozenset(i for i in vertices if {i} not in subfamily)
            if not redundant:
                continue
            all_pairs = choose(redundant, 2)
            assert all(pair in subfamily for pair in all_pairs)
            core = [S for S in subfamily if len(S) == 1 or S <= redundant]
            for E in redundant:
                reps = {i: next(S for S in core if S-{E} == {i})
                        for i in vertices-{E}}
                assert sum(E in S for S in reps.values()) == len(redundant)-1
                assert len(core) == len(reps)+comb(len(redundant)-1, 2)
            checked += 1
    return checked


def mask_check():
    """Direct partner subsets on eight incidents with all three triangle orientations free."""
    vertices = frozenset(range(8))
    triangle_pairs = choose(range(3), 2)
    checked = 0
    for u in range(3):
        for ends in product(*triangle_pairs):
            for targets in product(vertices, repeat=u):
                colours = ends+tuple(range(3, 8))+targets
                sets = {}
                for size in range(1, 4-u):
                    for mask in choose(vertices, size):
                        labels = [j for j, c in enumerate(colours) if c in mask]
                        sets[mask] = {part for k in range(2, len(labels)+1)
                                      for part in choose(labels, k)}
                singles = set().union(*(v for mask, v in sets.items() if len(mask) == 1))
                base = multi(2+u)
                assert len(singles) <= base
                full = []
                for mask, family in sets.items():
                    if len(mask) == 1:
                        continue
                    cap = multi(len(mask)+1+u)
                    if len(family) > cap-base:
                        assert len(family) == cap and singles <= family
                        full.append(family)
                if full:
                    assert len(set.intersection(*full)) >= base
                checked += 1
    return checked


def all_partitions_check():
    """Independent traversal of every sorted list on the indicated small tables."""
    from itertools import combinations_with_replacement
    count = cases = 0
    for r in (7, 8, 9):
        for t in range(1, 10):
            found = set()
            for seq in combinations_with_replacement(range(1, r+1), t-1):
                count += 1
                x = z = 0
                for width in range(1, t):
                    u = t-1-width
                    low = seq[:width]
                    if max(low)+u >= 4:
                        continue
                    ones = low.count(1)
                    a = min(r+1, 3+sum(r+1-h for h in seq[width:]),
                            sum(low)-max(0, ones-(t-1)//2))
                    demand = 2*width+1-a
                    # f(2+u) is 1, 4 or 11. The two possible larger
                    # masks add 3 or 10 at u=0, and 7 at u=1.
                    room = (1, 4, 11)[u]+low.count(2)*(3, 7, 0)[u]+10*low.count(3)
                    if demand > room:
                        break
                    x = max(x, demand-low.count(2)-4*low.count(3))
                    z = max(z, demand)
                else:
                    found.add((r-2+sum(seq)-t, x, z))
            answer = {v for v in found if not any(
                w != v and all(a <= b for a, b in zip(w, v)) for w in found)}
            assert answer == set(triangle(r, t))
            cases += 1
    return count, cases


def check():
    print("Support patterns at five incidents", support_check())
    print("Triangle partner maps at eight incidents", mask_check())
    print("Sorted lists and complete tables", *all_partitions_check())
    rows = 0
    for m in range(10, 34):
        for r in range(7, m-1):
            e, t = r+1, m-1-r
            for G in range(e+1):
                frontier_rows = levels(r, e, t, G)
                assert bool(frontier_rows) == (comb(max(0, r-G), 2) <= t)
                for D, x, z, N in frontier_rows:
                    assert N == 2*comb(e-G, 2)
                    assert D >= max(0, r-G-1)*(r-3)
                    assert z >= x >= 0
                    assert any(a <= D and b <= x and c <= z
                               for a, b, c in bounds(7, r, e, t))
                    rows += 1
    print("Undominated rows with one extra, m=10..33", rows)
    print("m r e G and (D, X, Z, N)")
    for m in (16, 17):
        for G in (5, 6, 7):
            print(m, 8, 9, G, levels(8, 9, m-9, G))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
