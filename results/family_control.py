"""Finite controls for C018. Python 3.11+, no dependencies.

Exhaust the small assignments on two and three labels by bit masks.
Check their minima using a separate search on sets. Test the product
relation directly, without computing any function-space stage.
"""
from collections import Counter
from itertools import combinations, product


def subsets(v):
    for n in range(len(v) + 1):
        for s in combinations(sorted(v), n):
            yield frozenset(s)


def mask(v):
    return sum(1 << i for i in v)


def labels(s, m):
    return frozenset(i for i in range(m) if (s >> i) & 1)


def families(m):
    full = (1 << m) - 1
    required = [0, *(1 << i for i in range(m))]
    for extra in subsets(set(range(full)) - set(required)):
        a = sorted(set(required) | extra)
        if all(u in a for v in a for u in range(full) if u & v == u):
            yield a


def assignments(a, top):
    # Direct product of choices, followed by all comparable pairs.
    choices = [[y for y in range(top) if x & y == x] for x in a]
    for row in product(*choices):
        c = dict(zip(a, row))
        if all(c[x] & c[y] == c[x] for x in a for y in a if x & y == x):
            yield c


def other_minimum(v, faces):
    # Enumerate permitted palettes before filling faces from large to small.
    proper = set(subsets(v)) - {v}
    order = sorted(faces, key=lambda u: (-len(u), sorted(u)))

    def fill(palette, entries):
        if len(entries) == len(order):
            return True
        u = order[len(entries)]
        for y in palette:
            if u <= y and all(y <= z for t, z in entries.items() if u < t):
                if fill(palette, {**entries, u: y}):
                    return True
        return False

    return next(len(b) for b in subsets(proper) if fill(b, {}))


def check_minimizers(m, a, best, n):
    v = frozenset(range(m))
    faces = {labels(x, m) for x in a}
    assert other_minimum(v, faces) == n
    for c in best:
        assert len(set(c.values())) == n
        # A list with a repeated value and one spare still covers the range.
        cover = [*set(c.values()), c[0], (1 << m) - 1]
        assert len(cover) == n + 2 and all(y in cover for y in c.values())
        t = next(t for t in subsets(v) if all(mask(t) & y != mask(t)
                                              for y in c.values()))
        assert 2 <= len(t) <= n
        restricted = {u for u in faces if u <= t}
        assert other_minimum(t, restricted) == n
        projection = {u: labels(c[mask(u)], m) & t for u in restricted}
        assert all(u <= projection[u] < t for u in restricted)
        assert len(set(projection.values())) == n
        ext = {u: projection[u & t] | (v - t) for u in faces}
        assert len(set(ext.values())) == n
        assert all(u <= ext[u] < v for u in faces)
        assert all(ext[u] <= ext[w] for u in faces for w in faces if u <= w)


def test(a, top, t):
    for u in a:
        x, y = 0, 0
        for i, (p, q) in enumerate(t):
            if (u >> i) & 1:
                x |= p
                y |= q
        if x not in a or y == top:
            return False
    return any(not ((q >> i) & 1) for i, (_, q) in enumerate(t))


def ground(m, a, best):
    top = (1 << m) - 1
    cells = list(product(a, range(top)))
    related = bounded = 0
    for x in product(cells, repeat=m):
        u = v = 0
        for p, q in x:
            u |= p
            v |= q
        ok = test(a, top, x)
        related += ok
        if u in a and v < top:
            assert ok
            bounded += 1
    witness = [(1 << i, 0) for i in range(m)]
    assert test(a, top, witness)
    for c in best:
        assert not test(a, top, [(0, c[p]) for p, _ in witness])
    return len(cells), related, bounded


def negative():
    # The tuple passes, even though deleting coordinate zero leaves
    # the unbounded pair {1,2}. The uniform test of C013 would fail.
    a = [0, 1, 2, 3, 4]
    c = {u: u | 2 for u in a}
    assert c[0] and c[4] not in a and len(set(c.values())) == 3
    t = [(1, 0), (2, 0), (4, 0)]
    assert test(a, 7, t) and (2 | 4) not in a
    assert not test(a, 7, [(0, c[x]) for x, _ in t])
    # Two preserving maps on the two-label ground have pointwise
    # joins everywhere. Their pointwise join fails the test.
    a = [0, 1, 2]
    cells = list(product(a, range(3)))
    for x in product(cells, repeat=2):
        if test(a, 3, x):
            for j in (1, 2):
                assert test(a, 3, [(0, p & j) for p, _ in x])
    assert test(a, 3, [(1, 0), (2, 0)])
    assert not test(a, 3, [(0, 1), (0, 2)])
    # Keeping the old rank while restricting to a smaller ground can
    # produce a full set. The rank drop in the paper avoids this.
    rank = {0: 0, 1: 3, 2: 2, 4: 4}
    assert rank in list(assignments([0, 1, 2, 4], 7))
    assert rank[1] & ~4 == 3
    print("Negative controls: face deletion, pointwise joins, naive restriction")


def main():
    totals = Counter()
    print("m faces (masks) assignments minimum minimizers cells related bounded")
    for m in (2, 3):
        for a in families(m):
            tables = list(assignments(a, (1 << m) - 1))
            n = min(len(set(c.values())) for c in tables)
            best = [c for c in tables if len(set(c.values())) == n]
            check_minimizers(m, a, best, n)
            counts = ground(m, a, best)
            print(m, ",".join(map(str, a)), len(tables), n, len(best), *counts)
            totals[n] += 1
    assert totals == {3: 8, 7: 1}
    negative()


if __name__ == "__main__":
    main()
