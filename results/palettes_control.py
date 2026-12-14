"""Direct tests of the colouring and point-cover translations in A033.

The integers in a colouring name equivalence classes. An input or point
is a bit mask. The direct tests work without any symmetry of the labels.
"""
from itertools import combinations
from math import comb
from chain_control import contractions


def below(s, t):
    return s & t == s


def bits(v):
    return [1 << i for i in range(v.bit_length()) if v >> i & 1]


def sub(v):
    return [s for s in range(v+1) if below(s, v)]


def partitions(n):
    """Canonical colours in order of first appearance, including the empty input."""
    if not n:
        yield ()
        return
    for row in partitions(n-1):
        for a in range(max(row, default=-1)+2):
            yield row+(a,)


def supports(g, inputs):
    E = {}
    for s in inputs:
        E[g[s]] = E.get(g[s], 0) | s
    return E


def palette(g, s):
    return {g[t] for t in sub(s)}


def missing(g, v):
    E = supports(g, sub(v))
    return {i: frozenset(a for a in E if not i & E[a]) for i in bits(v)}


def rank(g, v):
    """Definition using all pairs of sets of the same colour."""
    return min(s.bit_count() for s in sub(v)
               if all(any(g[t] == g[u] and i & u
                          for t in sub(s) for u in sub(v))
                      for i in bits(v)))


def intervals(H):
    return [set(y for y in sub(x) if below(h, y)) for x, h in enumerate(H)]


def lift(g, v):
    E = supports(g, sub(v))
    F = []
    for s in sub(v):
        union = 0
        for a in palette(g, s):
            union |= E[a]
        F.append(union)
    return tuple(v ^ F[v ^ x] for x in sub(v)), {v ^ y for y in E.values()}


def check_reduction(g, v, k):
    """Return the number of retained labels and the rank of the restricted colouring."""
    q = len(set(g))
    B = missing(g, v)
    assert g[0] != g[v]
    maximal = {b for b in B.values() if g[0] in b and not any(b < c for c in B.values())}
    assert all(g[v] not in b for b in maximal)
    assert len(maximal) <= comb(q-2, (q-2)//2)
    kept = {b: min(i for i in B if B[i] == b) for b in maximal}
    w = sum(kept.values())
    # Include unused names when comparing the old and new incidence rows.
    unused = set(g) - {g[t] for t in sub(w)}
    new = {i: b | unused for i, b in missing(g, w).items()}
    for s in sub(w):
        if s.bit_count() < k:
            P = palette(g, s)
            assert g[s] not in set().union(*(B[i] for i in bits(s)))
            assert any(P <= b <= new[i] for b, i in kept.items())
    # The completed table uses the old top colour everywhere at size k and above.
    capped = {s: g[s] if s.bit_count() < k else g[v] for s in sub(w)}
    assert rank(capped, w) == k
    restricted = rank(g, w)
    assert restricted >= k
    return len(kept), restricted


def colour_tests(m):
    v = (1 << m)-1
    count = reduced = raised = larger_image = 0
    minimum = [1 << m]*(m+1)
    for g in partitions(v+1):
        count += 1
        k = rank(g, v)
        H, points = lift(g, v)
        assert all(below(H[x], x) and all(below(H[y], H[x]) for y in sub(x))
                   for x in sub(v))
        assert m-max((x ^ H[x]).bit_count() for x in sub(v)) == k
        assert all(I & points for I in intervals(H))
        assert len(points) <= len(set(g))
        larger_image += len(set(H)) > len(set(g))
        minimum[k] = min(minimum[k], len(set(g)))
        if k:
            size, new = check_reduction(g, v, k)
            reduced += size < m
            raised += new > k
    assert minimum == [2**j for j in range(m+1)]
    print(f"{m} labels. {count} partitions, minima {minimum}, "
          f"{reduced} reduced, {raised} raised rank, {larger_image} larger images.")
    return count


def point_tests(m):
    v = (1 << m)-1
    maps = covers = smaller = 0
    for H in contractions(m):
        maps += 1
        rows = intervals(H)
        k = m-max(x.bit_count() for x, y in enumerate(H) if not y)
        for n in range(1, len(set(H))+1):
            pointset = next((set(p) for p in combinations(sub(v), n)
                             if all(I.intersection(p) for I in rows)), None)
            if pointset:
                break
        assert pointset and n >= 2**k
        smaller += n < len(set(H))
        # Test every cover, not just the first minimum. Select the least
        # numbered point in each interval and compute the resulting rank directly.
        for mask in range(1, 1 << (v+1)):
            pts = {p for p in sub(v) if (1 << p) & mask}
            if not all(I & pts for I in rows):
                continue
            covers += 1
            g = tuple(min(rows[v ^ s] & pts) for s in sub(v))
            assert len(set(g)) <= len(pts) and rank(g, v) >= k
    print(f"{m} labels. {maps} contractions, {covers} covers, "
          f"{smaller} with cover smaller than image.")
    return maps


def gap_example(s, extra):
    """Colour the two copies and, optionally, s independent labels. Compute F by unions."""
    whole = (1 << s)-1
    old = (1 << (2*s))-1
    v = (1 << (2*s+extra))-1
    k = 2+extra

    def name(x):
        if extra and x.bit_count() >= k:
            return v
        a, b, t = x & whole, (x >> s) & whole, x & ~old
        if a == b == 0:
            return t
        if (a | b).bit_count() == 1:
            return t | (a | b) | ((a | b) << s)
        if a and b:
            return t | old
        return t | (whole if a else whole << s)

    g = tuple(map(name, range(v+1)))
    E = supports(g, range(v+1))
    F = [E[a] for a in g]
    for i in bits(v):
        for x in range(v+1):
            if x & i:
                F[x] |= F[x ^ i]
    rows = [{a for a in E if not i & E[a]} for i in bits(v)]
    assert all(not a <= b for i, a in enumerate(rows) for j, b in enumerate(rows) if i != j)
    assert min(x.bit_count() for x, z in enumerate(F) if z == v) == k
    if not extra:
        assert len(E) == s+4
        assert len(set(F)) == 2**(s+1)-s-2
    else:
        assert extra == s and s >= 4
        assert len(E) == (s+4)*2**s-2
        half = [x for x in range(whole+1) if x.bit_count() == s//2]
        test = [a | (t << (2*s)) for a in half for t in half]
        assert all(x.bit_count() < k and F[x] == (whole | ((x & whole) << s)
                                                 | (x & ~old)) for x in test)
        assert len({F[x] for x in test}) == comb(s, s//2)**2
        paired = sum(comb(s, j)*comb(s, t) for j in range(2, s)
                     for t in range(s+2-j))
        assert len(set(F)) == (s+2)*2**s + 2*paired
    print(f"Gap, s={s}, rank {k}, {len(E)} colours, {len(set(F))} outputs.")


def controls():
    # The colour of the removed singleton also occurs at the empty set.
    g = (0, 0, 1, 1, 2, 3, 4, 2)
    assert rank(g, 7) == 1 and check_reduction(g, 7, 1) == (2, 2)
    for s in (3, 4, 5):
        gap_example(s, 0)
    for s in (4, 5, 6):
        gap_example(s, s)


if __name__ == "__main__":
    assert [colour_tests(m) for m in range(4)] == [1, 2, 15, 4140]
    # The zero-factor generator in chain_control does not encode the trivial cube.
    assert [point_tests(m) for m in range(1, 4)] == [2, 9, 216]
    controls()
