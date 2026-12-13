"""Independent numerical and finite checks for the paper-only refinement of C017."""
from fractions import Fraction
from itertools import combinations


def arithmetic():
    # Enumerate counts using the weaker rounded inequalities. At r >= 13,
    # n > 10 suffices. The bound for q+r follows algebraically in the paper.
    for r in range(6, 13):
        z = min(w for w in range(4*r+1) if w*(r-5) >= 4*r)
        q = min(a for a in range(4*r+1) if a*(r-4) >= 4*r)
        n = min(a for a in range(10*r+z+1) if a*(r-2) >= 10*r+z)
        assert r+q >= 16 and r+n >= 24
        print("rank five", r, "weight", z, "pairs", q, "pairs or triples", n)
    # For fixed m, larger weights can only increase the two later bounds.
    print("m Z P N total")
    for m in range(8, 17):
        z = min(w for w in range(5*m+1) if w*(m-6) >= 5*m)
        p = min(a for a in range(15*m+z+1) if a*(m-3) >= 15*m+z)
        n = min(a for a in range(24*m+p+z+1) if a*(m-2) >= 24*m+p+z)
        assert 2*m+1+n >= (63 if m == 16 else 56)
        print(m, z, p, n, 2*m+1+n)


def projected():
    # Recompute the weighted constraints over all numbers of labels that
    # occur as endpoints of pairs of maximum support.
    for m in (9, 10, 11):
        bounds = []
        for s in range(m+1):
            z = Fraction(5*s, m-6) + Fraction(10*(m-s), m-5)
            weight = min(t for t in range(5*m+1) if t >= z)
            p = min(t for t in range(63) if t*(m-3) >= 15*m+weight)
            n = min(t for t in range(63) if t*(m-2) >= 24*m+s+p+weight)
            bounds.append((weight+s, n))
        w, n = map(min, zip(*bounds))
        print("projection", m, "minimum Z+s", w, "minimum N", n, "total", 2*m+1+n)
        assert 2*m+1+n >= 57


def subsets(s, k):
    return [frozenset(u) for j in range(k) for u in combinations(sorted(s), j)]


def table(k, missing):
    # Set inclusion is the order. Trigger a maximal support only when
    # at least two of its designated endpoints are in the input.
    b = frozenset(range(4))
    v = frozenset(range(k+2))
    w = v-b
    endpoints = frozenset(range(len(b)-missing))
    inputs = subsets(v, k)
    f = {u: (u | b if len(u & endpoints) >= 2 else u) for u in inputs}
    x = set(f.values()) | {v-{i} for i in v}
    assert all(a < v for a in x)
    assert all(f[frozenset([i])] == {i} for i in v)
    assert all(t <= f[t] <= f[u] for u in inputs for t in subsets(u, k))
    pairs = {t for t in inputs if len(t) == 2}
    values = {f[t] for t in pairs}
    used = {y: frozenset().union(*(t for t in pairs if f[t] == y)) for y in values}
    assert used[b] == endpoints
    assert sum(map(len, used.values())) >= (k-1)*len(v)
    if k == 6:
        for i, j in combinations(sorted(endpoints), 2):
            link = (v-b) | {j}
            atoms = {a: f[frozenset([i, a])] for a in link}
            assert len(link) == 5 and frozenset().union(*atoms.values()) == v
            for t in subsets(link, 5):
                out = f[t | {i}]
                assert {a for a in link if atoms[a] <= out} == t
            assert len({f[t | {i}] for t in subsets(link, 4) if t}) == 25
    if missing <= 1:
        for t in subsets(w, k):
            small = {f[t]} | {f[t | {i}] for i in b}
            here = {a for a in small if a & w == t}
            assert len(here) >= 3
            if t != w:
                assert b | t in x and b | t not in here
        assert len(x) >= 2**k-1
        if k == 5:
            assert len({f[u] for u in inputs if 1 <= len(u) <= 2}) >= 15
            assert len({f[u] for u in inputs if 1 <= len(u) <= 3}) >= 25
        assert len(used[b]) > len(b)-2
    else:
        # With two missing endpoints the unsaturated/sparse case applies.
        for y in values:
            d = len(b)+1-len(y)
            assert len(used[y]) <= min(len(b)-1, (len(b)-2)*d)
    print("rank", k, "missing endpoints", missing, "entries", len(x))


if __name__ == "__main__":
    # The rank-five proper-subset table has 15 nonempty outputs through
    # size two. This attains |B|+13 and rules out a proposed |B|+14.
    cube = subsets(range(5), 5)
    count = sum(1 for t in cube if 1 <= len(t) <= 2)
    assert count == 2 + 13 and count < 2 + 14
    print("rank five proper subsets, nonempty through size two", count)
    arithmetic()
    projected()
    for rank in (5, 6):
        for omitted in (0, 1, 2):
            table(rank, omitted)
