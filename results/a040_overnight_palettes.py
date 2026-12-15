"""Exact controls for tournament tags and singleton palettes. Python 3.12.4."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def short_sets(items, k):
    for size in range(k):
        for part in combinations(items, size):
            yield frozenset(part)


def mask(indices):
    return sum(1 << x for x in indices)


def small_tournament():
    # The seven cyclic translates of {1, 2, 4} as out-neighbourhoods.
    tags = range(7)
    beats = [frozenset((v+d) % 7 for d in (1, 2, 4)) for v in tags]
    assert all((v in beats[u]) != (u in beats[v]) for u, v in combinations(tags, 2))
    pairs = list(combinations(tags, 2))
    winner = {}
    for p in pairs:
        v, = [t for t in tags if set(p) <= beats[t]]
        winner[frozenset(p)] = v
    labels = [(u, a) for u in tags for a in short_sets(sorted(beats[u]), 3)]
    indices = range(len(labels))
    full = mask(indices)
    demands = {}
    for s in short_sets(indices, 3):
        p = {labels[x][0] for x in s}
        forbidden = mask(i for i, (_, a) in enumerate(labels) if p <= a)
        assert not forbidden & mask(s) and forbidden
        demands[mask(s)] = forbidden

    # The test at rank three uses just one group. Enumerate the full
    # point distribution for p=1/5, counting in units of 1/5^7.
    points = [(mask(i for i, (_, a) in enumerate(labels) if t.isdisjoint(a)),
               4**(7-len(t))) for t in short_sets(tags, 8)]
    assert sum(weight for _, weight in points) == 5**7
    minimum = min(sum(w for b, w in points if b & s == s and not b & absent)
                  for s, absent in demands.items() if s)
    assert minimum*14 >= 5**7
    print("seven tags, rank 3, labels", len(labels), "short inputs", len(demands))
    print("  direct minimum over nonempty inputs", Fraction(minimum, 5**7),
          "bound", Fraction(1, 14))

    # In each instance use the union of the chosen singleton classes
    # through size two, then the full set. Verify all short intervals.
    def check_coloring(colors):
        classes = [mask(j for j, b in enumerate(colors) if b == c) for c in tags]

        def answer(s):
            if s.bit_count() >= 3:
                return full
            value = 0
            for x in indices:
                if (s >> x) & 1:
                    value |= classes[colors[x]]
            return value

        for s, absent in demands.items():
            value = answer(s)
            assert value & s == s and not value & absent
        palettes = [{colors[i] for i, (v, _) in enumerate(labels) if v == u}
                    for u in tags]
        bad = {}
        for p, w in winner.items():
            color = colors[labels.index((w, p))]
            bad[p] = {u for u in tags if color not in palettes[u]}
            assert p <= bad[p] and w not in bad[p]
        good = []
        for kset in combinations(tags, 3):
            kset = frozenset(kset)
            if any(u in bad[kset-{u}] for u in kset):
                continue
            good.append(kset)
            x, y = {}, {}
            for u in kset:
                other = kset-{u}
                y[u] = labels.index((winner[other], other))
                x[u] = next(i for i, (t, _) in enumerate(labels)
                            if t == u and colors[i] == colors[y[u]])
            for active in short_sets(sorted(kset), 4):
                row = answer(mask(x[u] for u in active))
                assert {u for u in kset if row & (1 << y[u])} == active
        if not good:
            assert sum(len(d) for d in bad.values()) >= 2*len(pairs)+comb(7, 3)
        return good

    # No successful triple for the coloring by tag alone. For each v,
    # change three colors to realize a successful triple at its out-set.
    own = [t for t, _ in labels]
    assert not check_coloring(own)
    total = 0
    for v, targets in enumerate(beats):
        colors = own.copy()
        for u in targets:
            colors[labels.index((v, targets-{u}))] = u
        good = check_coloring(colors)
        assert targets in good
        total += len(good)
    print("  successful triples by tag alone 0, across seven changes", total)
    print("  membership patterns checked", 8*total)


def edge_check():
    # The same outsiders may be tested against two disjoint pairs.
    edges = list(combinations(range(6), 2))
    counts = [0, 0]
    examples = [((0, 1), (2, 3)), ((0, 1), (1, 2))]
    for bits in product((0, 1), repeat=len(edges)):
        arcs = {(x, y) if bit else (y, x) for bit, (x, y) in zip(bits, edges)}
        for j, pairs in enumerate(examples):
            if not any((t, x) in arcs and (t, y) in arcs
                       for x, y in pairs for t in (4, 5)):
                counts[j] += 1
    probs = [Fraction(a, 2**len(edges)) for a in counts]
    assert probs[0] == Fraction(3, 4)**4 and probs[1] != probs[0]
    print("six tags, tournaments", 2**len(edges), "no tested wins")
    print("  disjoint pairs", probs[0], "overlapping pairs", probs[1])


def existence(k):
    colors = 2**k
    n = 64*k**4*colors**2
    a = n // (4*k**3)
    log_upper = (n-1).bit_length()
    assert log_upper <= 10*k and a*8*k**3 >= n
    assert 2*k*a*(k-1)**2 < n
    assert n >= 4*k*a*(k-1)
    assert (n+a)*colors + a*(k-1)*log_upper <= 3*n*colors
    assert a*n >= 2*k*colors * (4*n*colors)
    assert (k-1)*log_upper*colors - n < -2*colors
    return log_upper


def budgets(k):
    # Obtain the group sizes from the successive binary shifts of k.
    shifts = [k >> j for j in range(k.bit_length())]
    groups = [u-v for u, v in zip(shifts, shifts[1:])]
    assert sum(groups) == k-1
    factors = []
    for q in groups:
        size = (k-1)*q
        factor = (87*(size+1)+31)//32
        # Direct check of factor * p * (1-p)^size >= 1.
        assert factor * size**size >= (size+1)**(size+1)
        factors.append(factor)
    d = prod(factors)
    length = k*(k-1)*existence(k)+1
    integral = (7*length*d+9)//10+2
    print("rank", k, "groups", groups, "factors", factors)
    print("  D", d, "L", length)
    print("  fractional", d+2, "integral", integral, "target", 2**k)
    return d+2, integral


if __name__ == "__main__":
    assert __debug__
    small_tournament()
    edge_check()
    for rank in range(2, 257):
        existence(rank)
    print("existence inequalities checked at ranks 2 through 256")
    assert Fraction(8, 3) + Fraction(1, 24)/(1-Fraction(1, 5)) == Fraction(87, 32)
    z = Fraction(7, 10)
    assert 1 + z + z**2/2 + z**3/6 > 2
    assert budgets(49)[0] < 2**49
    assert budgets(84)[1] < 2**84
