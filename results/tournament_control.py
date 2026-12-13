"""Finite controls for C016. No proof of any unbounded assertion."""
from itertools import combinations, product
from collections import Counter


def controls(n):
    # Each pair may retain the left vertex, the right one, or both.
    vertices = [1 << i for i in range(n)]
    full = (1 << n) - 1
    pairs = [a | b for a, b in combinations(vertices, 2)]
    choices = [[v for v in vertices if v & p] + [p] for p in pairs]
    subsets = range(full + 1)
    pos = {v: i for i, v in enumerate(vertices)}
    histogram = Counter()
    for outputs in product(*choices):
        beaten = [0] * n
        for p, output in zip(pairs, outputs):
            # Break a tie by choosing the smaller index.
            winner = output & -output
            beaten[pos[winner]] |= p ^ winner
        # Work with possible output intervals, allowing arbitrary extra
        # winners even if their choices on larger inputs are inconsistent.
        good = set()
        owner = {}
        for s in subsets:
            if any(not (x & s) and not (beaten[pos[x]] & s) for x in vertices):
                continue
            good.add(s)
            mandatory = 0
            for p, output in zip(pairs, outputs):
                if p & s == p:
                    mandatory |= output
            for value in (mandatory, s):
                # A tournament has at most one vertex with no win in s.
                assert (s ^ mandatory).bit_count() <= 1
                assert owner.setdefault(value, s) == s
        assert all(s in good or full ^ s in good for s in subsets)
        assert len(good) >= 1 << (n - 1)
        histogram[len(good)] += 1
    assert sum(histogram.values()) == 3**len(pairs)
    assert min(histogram) == 1 << (n - 1)
    print(n, "labels,", sum(histogram.values()), "pair tables, good sets", sorted(histogram.items()))


def larger_edges():
    # Each unordered triple chooses one of its labels. H(s) is the union of
    # the winners of the triples contained in s.
    v = frozenset(range(1, 6))
    subs = [frozenset(t) for n in range(6) for t in combinations(sorted(v), n)]

    def test(winner):
        choices = {t: winner(t) for t in subs if len(t) == 3}
        assert all(w in t for t, w in choices.items())
        h = {s: frozenset(w for t, w in choices.items() if t <= s) for s in subs}
        assert all(h[s] <= s and bool(h[s]) == (len(s) > 2) for s in subs)
        assert all(h[a] <= h[b] for a in subs for b in subs if a <= b)
        good = {s for s in subs if all(x in h[s | {x}] for x in v - s)}
        return h, good

    # A pair of good sets with the same nonempty image.
    def choose(t):
        for pair in [{1, 2}, {4, 5}]:
            if pair <= t:
                return next(iter(t - pair))
        return min(t)

    a, b = frozenset({1, 2, 3}), frozenset({3, 4, 5})
    h, good = test(choose)
    assert a in good and b in good and h[a] == h[b] == {3}
    print("triple winners, collision 123 and 345 at 3, total outputs", len(set(h.values())))
    # For smallest-label wins a good set must contain both 4 and 5.
    h, good = test(min)
    assert {4} not in good and v - {4} not in good
    assert len(set(h.values())) == 8
    print("triple winners, neither 4 nor 1235 good, total outputs", len(set(h.values())))


    # Retaining only triple winners can increase the image. Compare the
    # least-label rule with two exceptions, then add 5 on the upper cone
    # of 1245. Verify both maps by all inclusions, without a search.
    g, _ = test(lambda t: 4 if t == {1, 4, 5} else 5 if t == {3, 4, 5} else min(t))
    h = {s: w | {5} if {1, 2, 4, 5} <= s else w for s, w in g.items()}
    assert all(h[s] <= s and bool(h[s]) == (len(s) > 2) for s in subs)
    assert all(h[a] <= h[b] for a in subs for b in subs if a <= b)
    assert all(g[s] == frozenset().union(*(h[t] for t in subs if len(t) == 3 and t <= s))
               for s in subs)
    assert (len(set(h.values())), len(set(g.values()))) == (9, 10)
    print("retaining only triple winners increases the number of outputs from 9 to 10")


if __name__ == "__main__":
    for n in range(1, 6):
        controls(n)
    larger_edges()
