"""Exact counts for notes/2026-12-15-a040-delete.md.

Run python3 -B results/a040_overnight_delete.py with assertions enabled.
The frontier contains lower bounds on necessary costs, not actual assignments.
"""
from functools import cache
from itertools import combinations, product
from math import comb


def multi(n):
    """Number of subsets of size at least two."""
    return (1 << n) - 1 - n


def partitions(n, slots, cap):
    """Descending positive partitions of n into slots parts each at most cap."""
    if slots == 0:
        if n == 0:
            yield ()
        return
    for x in range(min(cap, n + 1 - slots), (n + slots - 1)//slots - 1, -1):
        for rest in partitions(n-x, slots-1, x):
            yield (x,) + rest


def allowances(k, e, t, kept, dropped):
    """Upper bounds on incident, arbitrary multi-input, listed, and long cases."""
    u = len(kept)
    ones = dropped.count(1)
    incident = min(e, sum(dropped)-ones+min(ones, t//2), u*e-sum(kept))
    arbitrary = sum(multi(s+u) for s in dropped if s > 1)
    if ones:
        arbitrary += multi(1+u)
    listed = sum(multi(s) for s in dropped)
    long = sum(comb(s, k-3) for s in dropped)
    return incident, arbitrary, listed, long


def pressure(k, e, s):
    """Return None for a contradiction, otherwise (extra, extra + strict)."""
    t = len(s)
    extra = strict_or_extra = 0
    # For u >= k-3 even s[u]=1 would allow too many partners.
    for u in range(min(k-3, t)):
        if s[u] + u > k-3:
            continue
        a, b, c, d = allowances(k, e, t, s[:u], s[u:])
        demand = 2*(t-u)+1-a
        if b < demand:
            return None
        extra = max(extra, demand-c)
        strict_or_extra = max(strict_or_extra, demand-d)
    return extra, strict_or_extra


def minimal(points):
    """Delete dominated triples, including duplicates."""
    answer = []
    for d, x, y in sorted(points):
        if not any(a <= x and b <= y for _, a, b in answer):
            answer.append((d, x, y))
    return tuple(answer)


@cache
def frontier(k, e, t):
    """Sparse case, triples bounding (total size deficit - t, X, X+Y)."""
    assert k >= 5 and e >= k-1 and t >= 0
    # This partition skips every cut. Its triple dominates all larger d.
    stop = tuple(max(1, k-2-j) for j in range(t))
    assert pressure(k, e, stop) == (0, 0)
    points = []
    for d in range(sum(stop)-t+1):
        for s in partitions(t+d, t, e-1):
            p = pressure(k, e, s)
            if p is not None:
                points.append((d, *p))
        if (d, 0, 0) in points:
            return minimal(points)
    raise AssertionError("missing upper endpoint")


def bounds(k, r, e, t):
    """Universal relaxation, allowing a dense extra only if e exceeds r."""
    assert k-1 <= r <= e <= r+t
    sparse = frontier(k, e, t)
    return sparse if e == r else minimal((*sparse, (r-3, 0, 0)))


def floors(points):
    """Deficit additions without restrictions, with X=0, and with X+Y=0."""
    return (min(d for d, _, _ in points),
            min(d for d, x, _ in points if x == 0),
            min(d for d, _, y in points if y == 0))


def subsets(pool, lo=0, hi=None):
    items = sorted(pool)
    for n in range(lo, min(len(items), hi if hi is not None else len(items))+1):
        for part in combinations(items, n):
            yield frozenset(part)


def small_assignment():
    """Direct example with two deleted labels, all coatoms, and a split block."""
    V = frozenset(range(7))
    k = 5
    i = 0
    L = frozenset((5, 6))
    R = V-L-{i}

    def output(S):
        D = set(S)
        if i in S and S & {3, 4}:
            D.update(L)
        if {1, 2} <= S:
            D.add(i)
            if S & L:
                D.add(3)
        return frozenset(D)

    C = {S: output(S) for S in subsets(V, hi=k-1)}
    # Choose containing coatoms on the top layer, still avoiding the
    # exceptional trace {1,2}. Every coatom has a witness.
    for S in C:
        if len(S) == k-1:
            C[S] = V-{min(V-C[S])}
    im = set(C.values())
    assert all(V-{x} in im and C[frozenset((x,))] == {x} for x in V)
    assert not C[frozenset()]

    def check(W, table):
        for S, D in table.items():
            assert S <= D < W
            assert all(table[S-{x}] <= D for x in S)
            assert len(D) <= len(W)-k+len(S)

    check(V, C)
    W = V-L
    G = {}
    for S in subsets(W, hi=k-1):
        D = C[S]
        G[S] = (D & R) | ({i} if i in S or L | {i} <= D else set())
    check(W, G)
    for h in L:
        assert {z for z in R if h not in C[frozenset((i, z))]} == {1, 2}
    projected = set(G.values())
    original = {A: {D for D in im if D & R == A} for A in subsets(R)}
    split = {A for A, block in original.items()
             if len(block) == 1 and A in projected and A | {i} in projected}
    assert split == {frozenset((1, 2))}
    assert len(projected) <= len(im) - 2*len(L) + len(split)
    for A in split:
        D, = original[A]
        inputs = [S for S in subsets(W, hi=k-1) if C[S] == D]
        assert {i in S for S in inputs} == {False, True}
        assert all(len(D) < len(V)-k+len(S) for S in C if C[S] == D and len(S) < k-1)
    print("Rank 5 example, sizes before and after", len(im), len(projected),
          "isolated split traces", len(split))


def small_masks(k, e, t):
    """Build partner sets explicitly for all full-cover masks of these sizes."""
    colours = frozenset(range(e))
    hidden = frozenset(range(e, e+t))
    options = [(M, c) for M in subsets(colours, 1, e-1) for c in colours-M]
    profiles = cuts = 0
    for choice in product(options, repeat=t):
        missing, assignment = zip(*choice)
        # Omit profiles already impossible by deleting a single hidden label.
        if any(len(M) == 1 and assignment.count(next(iter(M))) < 2 for M in missing):
            continue
        profiles += 1
        masks = dict(zip(sorted(hidden), missing))
        partner = dict(zip(sorted(hidden), assignment))
        for U in subsets(hidden, hi=k-4):
            L = hidden-U
            if not L or max(len(masks[h]) for h in L)+len(U) > k-3:
                continue
            cuts += 1
            a, b, c, d = allowances(k, e, t, tuple(len(masks[h]) for h in U),
                                   tuple(len(masks[h]) for h in L))
            singles, arbitrary, listed = set(), set(), set()
            for h in L:
                M = masks[h]
                singles.update(j for j in M if any(j not in masks[u] for u in U))
                eligible = M | {u for u in U if partner[u] in M}
                arbitrary.update(subsets(eligible, 2))
                listed.update(subsets(M, 2))
            assert len(singles) <= a and len(arbitrary) <= b
            assert len(listed) <= c and sum(len(J) == k-3 for J in listed) <= d
    print("Rank", k, "colours", e, "hidden", t,
          "profiles after singleton test", profiles, "legal cuts", cuts)


def all_orders(k, e, t):
    """Compare with the full Cartesian product and every retained subset."""
    points = set()
    for s in product(range(1, e), repeat=t):
        x = y = 0
        indices = frozenset(range(t))
        for U in subsets(indices, hi=t-1):
            L = indices-U
            if max(s[j] for j in L)+len(U) > k-3:
                continue
            a, b, c, d = allowances(k, e, t, tuple(s[j] for j in U),
                                   tuple(s[j] for j in L))
            target = 2*len(L)+1
            if a+b < target:
                break
            x = max(x, target-a-c)
            y = max(y, target-a-d)
        else:
            points.add((sum(s)-t, x, y))
    # Compare the minimal triples without relying on the sorting routine.
    full = {p for p in points if not any(
        q != p and all(m <= n for m, n in zip(q, p)) for q in points)}
    assert full == set(frontier(k, e, t))


def dense_check(r):
    """Minimum number of eligible supports covering all pairs of a labels."""
    for a in range(2, r+1):
        labels = set(range(a))
        optimum = min(len(S) + sum(not S.intersection(P)
                                   for P in combinations(labels, 2))
                      for S in subsets(labels))
        assert optimum == a-1


def rank_seven_recheck():
    """Independent composition and binomial enumeration of the complete table."""
    pieces = {(0, ())}
    for d in range(1, 11):
        for cuts in range(2**(d-1)):
            stops = [0] + [i+1 for i in range(d-1) if cuts & (1 << i)] + [d]
            parts = tuple(sorted(1+b-a for a, b in zip(stops, stops[1:])))
            pieces.add((d, parts))
    for e in range(7, 33):
        for t in range(26):
            triples = set()
            for d, parts in pieces:
                if len(parts) > t or any(s >= e for s in parts):
                    continue
                vals = (1,)*(t-len(parts)) + parts
                x = y = 0
                for u in range(min(4, t)):
                    left = vals[:t-u]
                    if left[-1]+u > 4:
                        continue
                    edges = min(sum(n for n in left if n >= 2)+min(left.count(1), t//2),
                                sum(e-v for v in vals[t-u:]), e)
                    need = 2*len(left)+1-edges
                    mult = left[left.count(1):] + ((1,) if 1 in left else ())
                    if sum(comb(z+u, j) for z in mult for j in (2, 3, 4)) < need:
                        break
                    x = max(x, need-sum(comb(z, j) for z in left for j in (2, 3, 4)))
                    y = max(y, need-left.count(4))
                else:
                    triples.add((d, x, y))
            minimal_triples = {v for v in triples if all(
                w == v or any(a > b for a, b in zip(w, v)) for w in triples)}
            assert minimal_triples == set(frontier(7, e, t))
    print("Composition and binomial recheck, 676 rank-seven tables including t=0")


def main():
    small_assignment()
    small_masks(5, 4, 3)
    small_masks(7, 6, 2)
    for k, e in ((5, 4), (6, 5), (7, 6), (7, 8)):
        for t in range(5):
            all_orders(k, e, t)
    print("All ordered profiles and retained subsets agree for 20 small tables")
    rank_seven_recheck()
    dense_check(10)
    print("Dense case support count checked through 10 labels")
    print("Rank 7 sparse additions d = total deficit - t")
    print("Entries a/b are unconditional and X=0 floors")
    print(" e   t=1 through 25")
    for e in range(7, 33):
        row = [floors(frontier(7, e, t)) for t in range(1, 26)]
        assert all(0 <= a <= b <= c <= 10 for a, b, c in row)
        print(f"{e:2d}  " + " ".join(f"{a}/{b}" for a, b, _ in row))
    print("Rank 7, e=r=8, triples (d, X, X+Y)")
    for t in range(4, 11):
        print("t", t, frontier(7, 8, t))
    print("114 comparison, m r t required obtained")
    for m, r, tau in ((13, 7, 1), (14, 7, 2), (14, 8, 2),
                      (15, 7, 3), (15, 8, 4), (16, 7, 2), (16, 8, 4)):
        t = m-r-1
        d = floors(bounds(7, r, r, t))[0]
        assert d >= tau
        print(m, r, t, tau, d)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()
