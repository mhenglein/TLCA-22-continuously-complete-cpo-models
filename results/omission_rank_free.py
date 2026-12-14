"""Exact controls for free inputs, distinct values, and their label counts."""

from itertools import combinations, product
from math import comb
from chain_control import contractions


def bits(x):
    while x:
        bit = x & -x
        yield bit
        x -= bit


def tournament(p, r):
    """Assign each orbit a common successor, preserving cyclic symmetry."""
    vertices = range(p)
    arcs = {i: {(i + s * s) % p for s in range(1, p)} for i in vertices}
    assert all(i not in arcs[i] for i in vertices)
    assert all((i in arcs[j]) != (j in arcs[i]) for i, j in combinations(vertices, 2))
    labels = list(map(frozenset, combinations(vertices, r)))
    b = {}
    for t in labels:
        if t in b:
            continue
        z = min(set.intersection(*(arcs[i] for i in t)))
        for j in vertices:
            u = frozenset((x + j) % p for x in t)
            assert u not in b
            b[u] = (z + j) % p
    assert set(b) == set(labels) and set(b.values()) == set(vertices)
    assert all(b[t] not in t and all(b[t] in arcs[x] for x in t) for t in labels)

    # Enumerate every possible set of vertices on short inputs. Every such
    # set has a witness using one of the actual labels per vertex.
    rows = {}
    for j in range(r + 1):
        for a in map(frozenset, combinations(vertices, j)):
            x = [next(t for t in labels if b[t] == v) for v in a]
            row = frozenset(t for t in labels if {b[u] for u in x} <= t)
            assert row and row.isdisjoint(x)
            assert row.isdisjoint(t for t in labels if b[t] in a)
            assert all(row <= rows[a - {v}] for v in a)
            if len(a) == r:
                assert row == {a}
            rows[a] = row
    assert len(set(rows.values())) == sum(comb(p, j) for j in range(r + 1))
    # Singleton tests use the same rows as the definition of freeness.
    good = {rows[frozenset()]} | {rows[frozenset({b[t]})] for t in labels}
    assert all(t not in rows[frozenset({b[u]})] or u not in rows[frozenset({b[t]})]
               for t, u in combinations(labels, 2))
    k = r + 1
    assert {sum(t in y for y in good) for t in labels} == {k}
    assert {sum(t in y for y in rows.values()) for t in labels} == {2**r}
    print(f"Rank {k} on {len(labels)} labels, {p} vertices. "
          f"Free rows {len(good)}, all rows {len(rows)+1}. "
          f"Per label {k} and {2**r}.")


def free(h, x):
    return all(h[x ^ i] & i for i in bits(x))


def coatom(h, k):
    """Check the inequalities on the actual intersections of equal-row classes."""
    m = len(h).bit_length() - 1
    rows = sorted({h[1 << j] for j in range(m)})
    p = len(rows)
    groups = [sum(1 << j for j in range(m) if h[1 << j] == y) for y in rows]
    arcs = [{j for j, c in enumerate(groups) if c & y} for y in rows]
    r = max(sum(i in arcs[j] for j in arcs[i]) for i in range(p))
    f = [p] * (k + 1)
    for t in range(k):
        for sel in combinations(rows, t):
            y = h[0]
            for u in sel:
                y &= u
            f[k-t] = min(f[k-t], sum(bool(c & y) for c in groups))
        if t:
            f[k-t] = min(f[k-t], f[k-t+1])
    a = max(sum(bool(i & y) for y in rows) for i in bits(h[0]))
    for s in range(1, k+1):
        assert f[s] >= s
        if s < k:
            assert m * comb(a, k-s) >= comb(p, k-s) * f[s]
        if s >= 2:
            assert f[s] >= 2*f[s-1] - r + 1
            assert f[s-1] <= r or f[s] >= k
        if s >= r+2:
            assert f[s] >= r-1 + 2**(s-r-2) * (k-r+1)


def small():
    for m in range(1, 5):
        n = cases = tests = 0
        v = (1 << m) - 1
        for tab in contractions(m):
            n += 1
            h = [tab[v ^ s] for s in range(v+1)]
            k = min(x.bit_count() for x, y in enumerate(h) if not y)
            if not k:
                continue
            inputs = {x for x in range(v+1) if free(h, x)}
            values = {h[x] for x in inputs}
            short = {h[x] for x in inputs if x.bit_count() < k}
            assert sum(sum(bool(y & i) for y in short) >= k for i in bits(v)) >= k
            if k <= 3:
                assert len(values) >= 1 << k
            cases += 1
            if h[0] == v and k >= 2:
                coatom(h, k)
                tests += 1
        print(f"{m} labels, {n} maps, {cases} positive ranks, {tests} coatom tests.")


def four():
    pairs = list(combinations(range(4), 2))
    n = 0
    for rows in product(range(16), repeat=4):
        if any(rows[i] >> i & 1 for i in range(4)):
            continue
        if any(not rows[i] & rows[j] for i, j in pairs):
            continue
        n += 1
        mutual = [(i, j) for i, j in pairs if rows[i] >> j & 1 and rows[j] >> i & 1]
        assert len(mutual) >= 2
        for z, w in pairs:
            a = (1 << z) | (1 << w)
            assert any(not rows[i] & rows[j] & a for i, j in mutual)
    assert n == 115
    print(f"{n} four-vertex graphs with common out-neighbors, no covering pair.")


def cyclic():
    v = 127
    def row(x):
        c = x
        for i in range(7):
            y = [1 << ((i + j) % 7) for j in range(6)]
            if x & y[0]:
                if x & y[1]:
                    c |= y[3]
                if x & y[2]:
                    c |= y[1] | y[5]
                if x & y[3]:
                    c |= y[2] | y[4]
        return v ^ c
    h = [row(x) for x in range(v+1)]
    assert all(not h[x] & x and all(not h[x] & ~h[x ^ i] for i in bits(x))
               for x in range(v+1))
    assert min(x.bit_count() for x, y in enumerate(h) if not y) == 3
    assert all(h[x] == v ^ x for x in bits(v))
    inp = {x for x in range(v+1) if free(h, x)}
    assert inp == {x for x in range(v+1) if x.bit_count() <= 2}
    assert (len(inp), len({h[x] for x in inp}), len(set(h))) == (29, 22, 30)
    for x, y, d in [(7, 63, 2), (11, 95, 8), (13, 63, 4), (19, 123, 2), (21, 127, 1)]:
        assert (v ^ h[x]) == y and sum(i for i in bits(x) if not h[x ^ i] & i) == d
    for i in bits(v):
        face = [h[x | i] for x in range(v+1)]
        w = [x for x in range(v+1) if not x & i and free(face, x)]
        assert len(w) == len({face[x] for x in w}) == 12
        assert max(x.bit_count() for x in w) == 2
        assert all(x.bit_count()+1+2+2 < 9 for x in w)
    print("Cyclic example. Full 30, free 22 on 29 inputs. Every face 12 on 12.")
    print("Three copies reset at nine. Free", 22**3, "and each face", 12*22**2,
          "by products.")


def sources():
    v = 1023
    def c(x):
        y = x
        for side in (31, 992):
            if (x & side).bit_count() >= 2:
                y |= v ^ side
        return y
    assert max((c(x) ^ x).bit_count() for x in range(v+1)) == 6
    assert len({c(x) for x in range(v+1)}) == 87
    for fixed in (0, *bits(v)):
        incoming = set()
        face = {x for x in range(v+1) if x & fixed == fixed}
        for x in face:
            incoming.update(x | i for i in bits(v ^ x) if c(x) & i)
        assert len(face - incoming) == (47 if fixed else 88)
    print("Two groups of five. Sources 88, every positive face 47. Full image 87.")


if __name__ == "__main__":
    tournament(7, 2)
    tournament(19, 3)
    four()
    cyclic()
    sources()
    small()
