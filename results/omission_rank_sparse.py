"""Small deterministic controls of the partition construction.  No solver."""
from itertools import combinations


def parts(n):
    if not n:
        yield ()
        return
    z = 1 << (n-1)
    for P in parts(n-1):
        yield P + (z,)
        for i, a in enumerate(P):
            yield P[:i] + (a | z,) + P[i+1:]


def bits(v):
    while v:
        b = v & -v
        yield b
        v -= b


def thin(V, P):
    # Try deterministic deletion orders. Bits here index whole partitions.
    covers = {g: sum(1 << j for j, p in enumerate(P)
                     if all((g & a).bit_count() == 1 for a in p))
              for g in range(1, V+1)}
    def trial(a):
        keep = set(covers)
        for g in sorted(covers, key=lambda x: (x*a) & V):
            hits = 0
            for h in keep - {g}:
                hits |= covers[h]
            if hits == (1 << len(P))-1:
                keep.remove(g)
        return sorted(keep)
    return min((trial(a) for a in range(1, V+1, 2)), key=lambda G: (len(G), G))


def reserve(G):
    # Match each transversal mask g to a different one-smaller subset.
    owner = {}
    def add(g, seen):
        for i in bits(g):
            u = g ^ i
            if u not in seen:
                seen.add(u)
                if u not in owner or add(owner[u], seen):
                    owner[u] = g
                    return True
        return False
    for g in G:
        assert add(g, set())
    assert sorted(owner.values()) == G
    return owner


def matrices(n):
    # Binary reduced row echelon matrices of all row ranks, labelled columns.
    for r in range(n+1):
        for pivots in combinations(range(n), r):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p+1, n) if j not in pivots]
            for pat in range(1 << len(free)):
                c = [0]*n
                for i, j in enumerate(pivots):
                    c[j] = 1 << i
                for l, (i, j) in enumerate(free):
                    if pat >> l & 1:
                        c[j] |= 1 << i
                yield r, c


def closes(s, columns):
    span = {0}
    for i in bits(s):
        a = columns[i.bit_length()-1]
        if a in span:
            return False
        span |= {x ^ a for x in span}
    return sum(a in span for a in columns) >= len(columns)-1


def check(n):
    v = (1 << n)-1
    P = list(parts(n))
    assert len(P) == len(set(P)) == {6: 203, 7: 877}[n]
    G = thin(v, P)
    # Recheck directly by meeting all classes and counting labels.
    private = {}
    for p in P:
        assert sum(p) == v
        hits = [g for g in G if g.bit_count() == len(p) and all(g & a for a in p)]
        assert hits
        if len(hits) == 1:
            private[hits[0]] = p
    assert sorted(private) == G
    for g, p in private.items():
        # Mark the first class. Test the binary row-sum proof on every column.
        for h in G:
            if h.bit_count() == len(p):
                count = sum(not (h ^ i) & p[0] and all((h ^ i) & b for b in p[1:])
                            for i in bits(h))
                assert count % 2 == (g == h)
    F = [v ^ g for g in G]
    assert all(any(x ^ i in F for i in bits(x)) for x in range(1, v+1))
    owner = reserve(G)
    assert all((v ^ g) in F and not u & ~g and (u ^ g).bit_count() == 1
               for u, g in owner.items())
    byrank = [[s for s in F if r-1 <= s.bit_count() <= r] for r in range(n+1)]
    counts = [0]*(n+1)
    for r, c in matrices(n):
        counts[r] += 1
        assert any(closes(s, c) for s in byrank[r])
    assert sum(counts) == {6: 2825, 7: 29212}[n]
    print('n', n, 'partitions', len(P), 'private columns', len(G), 'reserved', len(owner))
    print('row counts', [sum(s.bit_count() == j for s in F) for j in range(n)])
    print('binary echelon matrices by rank', counts)
    print('complementary row masks', sorted(F))


if __name__ == '__main__':
    assert __debug__
    check(6)
    check(7)


from itertools import combinations as layer_combinations
from math import comb
from collections import Counter


def rigid_check():
    """Check all systems with one winner per (d+1)-set in the indicated ranges."""
    from itertools import product
    for n, d in [(4, 1), (5, 2), (5, 3), (6, 4)]:
        k = n-d
        labels = tuple(1 << i for i in range(n))
        layers = [[sum(s) for s in layer_combinations(labels, r)] for r in range(n+1)]
        v = (1 << n)-1
        hist = Counter()
        for winners in product(*([i for i in labels if i & x] for x in layers[d+1])):
            h = [0]*(v+1)
            for x, i in zip(layers[d+1], winners):
                h[x] = i
            for r in range(d+2, n+1):
                for x in layers[r]:
                    for i in labels:
                        if x & i:
                            h[x] |= h[x ^ i]
            g = max(sum(bool(h[p | i] & i) for i in labels if not i & p)
                    for p in layers[d])
            hist[g] += 1
            assert g*(d+1) >= k
            for r in range(k+1):
                vals = set(map(h.__getitem__, layers[d+r]))
                assert min(map(int.bit_count, vals)) >= r
                assert len(vals) >= comb(min(k, g+1), r)
                if g < k and 2 <= r <= g+1:
                    assert sum(y.bit_count() > r for y in vals) >= comb(g-1, r-2)
                if r >= 2 and max(map(int.bit_count, vals)) == r:
                    assert g == k
                    assert any(all(y in vals for y in layers[r] if y & p == 0)
                               for p in layers[d])
        print('m', n, 'd', d, 'winner systems', sum(hist.values()), 'by g', sorted(hist.items()))


if __name__ == '__main__':
    assert __debug__
    rigid_check()
