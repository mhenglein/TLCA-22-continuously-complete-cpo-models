"""Exact controls for the coatom compression obstruction. Run with python3 -B.

The seven-label test uses the actual image throughout. The fourteen-label
example tests eligibility and the small-boundary properties, without claiming
the general projection obstruction for that miniature cluster tournament.
The 223-cluster test checks only the finite hypotheses of the ordinary proof.
"""

from collections import Counter
from itertools import combinations
from math import comb


def bits(mask):
    while mask:
        i = mask & -mask
        yield i
        mask ^= i


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def paley(p):
    assert p % 4 == 3 and all(p % q for q in range(2, p))
    residues = {x * x % p for x in range(1, p)}
    assert len(residues) == (p - 1) // 2
    assert residues.isdisjoint({-x % p for x in residues})
    out = [sum(1 << ((a + x) % p) for x in residues) for a in range(p)]
    incoming = [sum(1 << a for a in range(p) if out[a] & (1 << b)) for b in range(p)]
    assert all((out[a] ^ incoming[a]) == ((1 << p) - 1) ^ (1 << a) for a in range(p))
    return out, incoming


def audit(h, d):
    full = len(h) - 1
    n = full.bit_count()
    assert len(h) == 1 << n
    rows = set(h)
    for x, y in enumerate(h):
        assert not y & ~x
        assert (x ^ y).bit_count() <= d
        assert bool(y) == (x.bit_count() > d)
        assert all(not h[x ^ i] & ~y for i in bits(x))
    k = n - d
    c = [full ^ h[full ^ x] for x in range(full + 1)]
    assert all(x & ~y == 0 and (y != full) == (x.bit_count() < k) for x, y in enumerate(c))
    assert c[0] == 0 and all(c[i] == i and (full ^ i) in set(c) for i in bits(full))
    return rows


def relaxed_rank(u, rows):
    """Best possible rank even allowing independent choices in the projection."""
    traces = {y & u for y in rows}
    assert 0 in traces
    loss = max(min((x ^ y).bit_count() for y in traces if not y & ~x) for x in subsets(u))
    return u.bit_count() - loss


def seven():
    n = 7
    full = (1 << n) - 1
    out, incoming = paley(n)
    h = [sum(1 << j for j in range(n) if x & (1 << j) and x & out[j])
         for x in range(full + 1)]
    rows = audit(h, 1)
    assert all((out[a] & out[b]).bit_count() == (incoming[a] & incoming[b]).bit_count() == 1
               for a, b in combinations(range(n), 2))
    assert all(any(not h[x | v] & v for v in bits(full ^ x))
               for x in range(full + 1) if x.bit_count() == 2)
    layers = tuple(sum(y.bit_count() == j for y in rows) for j in range(n + 1))
    assert layers == (1, 7, 21, 14, 28, 21, 7, 1)
    print('Paley 7 rows:', len(rows), 'layers:', layers)
    profiles = Counter()
    ors = ands = 0
    for i in bits(full):
        others = full ^ i
        positive = {y ^ i for y in rows if y & i}
        assert len(positive) == 51
        # All coordinate projections, even if one forgets monotonicity.
        upper = {u: relaxed_rank(u, positive) for u in subsets(others)}
        profiles.update(upper.values())
        assert max(upper.values()) == 4
        # A rank-four witness on five labels. Fix i and one victim.
        j = next(bits(out[i.bit_length() - 1]))
        u = others ^ j
        for x in subsets(u):
            y = h[x | i | j] & u
            assert h[x | i | j] & i and not y & ~x
            assert (x ^ y).bit_count() <= 1
            assert all(not (h[(x ^ z) | i | j] & u) & ~y for z in bits(x))
        # At minimum ground size, a monotone contraction in overlapping OR
        # groups needs one private bit per group. Six bits and target rank
        # five leave either the full projection, tested above, or five groups
        # with one spare bit. Rank five on five bits requires all 32 traces.
        for j in bits(others):
            u = others ^ j
            for extra in subsets(u):
                code = {(y & u) | (extra if y & j else 0) for y in positive}
                assert len(code) < 32
                ors += 1
        # A pair collapsed by AND can behave differently at this size.
        successes = []
        for a, b in combinations(bits(others), 2):
            u = others ^ a ^ b
            code = {(y & u) | (a if y & a and y & b else 0) for y in positive}
            if len(code) == 32:
                successes.append((a, b))
        assert len(successes) == 3
        ands += len(successes)
    assert sum(profiles.values()) == 7 * 64
    print('positive size 51 each; relaxed projection ranks:', sorted(profiles.items()))
    print('five-group OR tests:', ors, 'all fail; successful one-pair AND merges:', ands)


def fourteen():
    d, clusters = 2, 7
    n = d * clusters
    out, incoming = paley(clusters)
    vs = tuple(range(n))
    forbidden = [sum(1 << j for j in vs if j % d == i % d
                     and j // d % (d + 2) == (i // d + 1) % (d + 2)
                     and out[i // d] & (1 << (j // d))) for i in vs]
    h = [0] * (1 << n)
    counts = Counter()
    for triple in combinations(vs, d + 1):
        x = sum(1 << j for j in triple)
        eligible = [i for i in triple if not x & forbidden[i]
                    and any(incoming[i // d] & (1 << (j // d)) for j in triple)]
        assert eligible
        counts[len(eligible)] += 1
        h[x] = sum(1 << i for i in eligible)
    for x in range(1 << n):
        if x.bit_count() > d + 1:
            for z in bits(x):
                h[x] |= h[x ^ z]
    rows = audit(h, d)
    assert sum(counts.values()) == comb(n, d + 1)
    for i in vs:
        for b in range(clusters):
            if out[b] & (1 << (i // d)):
                assert h[(3 << (2 * b)) | (1 << i)] == (1 << i)
    print('miniature 14-label eligibility:', sorted(counts.items()), 'rows:', len(rows))


def cluster_conditions():
    # A concrete tournament meeting the three properties at d=2. No search
    # over 446-bit subsets. All nonempty sets of at most four cluster vertices
    # extend to four-sets. Every arc a->b is carried to 0->1 by the affine
    # Paley automorphism x |-> (x-a)/(b-a), since b-a is a nonzero square.
    p, d = 223, 2
    out, incoming = paley(p)
    colors = [sum(1 << i for i in range(j, p, d + 2)) for j in range(d + 2)]
    fixed = incoming[0] & incoming[1]
    common = min((fixed & incoming[u] & incoming[v]).bit_count()
                 for u, v in combinations(range(2, p), 2))
    via = min((out[a] & colors[(a + 1) % (d + 2)] & incoming[b]).bit_count()
              for a in range(p) for b in range(p) if a != b)
    beaters = min(s.bit_count() for s in incoming)
    assert (common, via, beaters) == (7, 8, 111)
    assert common and via >= 4 * d and 4 * beaters >= p
    assert p * d * (2**d - 1)**beaters * 4 < (2**d)**beaters
    print('223-cluster d=2 finite hypotheses:', common, via, beaters,
          'at least 3/4 fixed by union bound')


def extra():
    # Independent construction of the Paley 7 positive rows from the pairs.
    from itertools import permutations
    labels = tuple(range(7))
    wins = {(i, (i + u) % 7) for i in labels for u in (1, 2, 4)}
    four_rows = set()
    positive = set()
    for length in range(8):
        for x in combinations(labels, length):
            y = frozenset(i for i, j in wins if i in x and j in x)
            if length == 4:
                four_rows.add(y)
            if 0 in y:
                positive.add(y - {0})
    assert len(positive) == 51 and len(four_rows) == 35
    merges = []
    for a, b in combinations(labels[1:], 2):
        rows = {(y - {b}) if b in y else (y - {a}) for y in positive}
        if len(rows) == 32:
            merges.append((a, b))
    assert merges == [(1, 3), (2, 6), (4, 5)]
    # A separate shortcut would put all triples of six labels among
    # the first three labels of these rows, for some global order.
    # The ignored seventh label can be put last.
    histogram = Counter()
    for order in permutations(labels):
        triples = {tuple(i for i in order if i in row)[:3] for row in four_rows}
        histogram[sum(order[-1] not in t for t in triples)] += 1
    assert max(histogram) < comb(6, 3)
    print('zero-indexed AND merges for 0:', merges)
    print('prefix counts for 5040 orders:', sorted(histogram.items()))


if __name__ == '__main__':
    assert __debug__
    seven()
    fourteen()
    cluster_conditions()
    extra()
