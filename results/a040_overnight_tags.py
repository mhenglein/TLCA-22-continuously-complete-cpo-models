"""Controls for two levels of tags. Python 3.12.4 with assertions enabled."""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def short_subsets(items, k):
    for size in range(k):
        for choice in combinations(items, size):
            yield frozenset(choice)


def build(k):
    bases = range(k*k)
    tags = [(a, d) for a in bases for d in short_subsets(set(bases) - {a}, k)]
    beats = [frozenset(j for j, (b, e) in enumerate(tags) if b in d and a not in e)
             for a, d in tags]
    assert all(i not in beats[j] for i, row in enumerate(beats) for j in row)
    assert len(tags) <= k**(2*k)
    return tags, beats


def greedy(p, beats):
    chosen = []
    while p:
        g = min(p, key=lambda u: (sum(u in beats[t] for t in p), u))
        rest = frozenset(t for t in p if g in beats[t])
        assert len(rest) <= (len(p)-1)//2
        chosen.append(g)
        p = rest
    return chosen


def tags_and_holders(k):
    tags, beats = build(k)
    m = sum(comb(len(row), j) for row in beats for j in range(k))
    index = {tag: i for i, tag in enumerate(tags)}
    most = total = 0
    for p in short_subsets(range(len(tags)), k):
        a = frozenset(tags[i][0] for i in p)
        excluded = a.union(*(tags[i][1] for i in p))
        b = next(i for i in range(k*k) if i not in excluded)
        t = index[b, a]
        assert p <= beats[t]
        g = greedy(p, beats)
        most = max(most, len(g))
        assert all(not set(g) <= beats[u] for u in p)
        total += 1
    assert most <= k.bit_length()-1
    print("rank", k, "tags", len(tags), "labels", m, "short tag sets", total,
          "max chosen", most)


def all_small_intervals():
    # Directly test every physical short input at rank two.
    tags, beats = build(2)
    labels = [(i, a) for i, row in enumerate(beats) for a in short_subsets(row, 2)]
    full = frozenset(range(len(labels)))
    points = {full, frozenset()}
    for g in range(len(tags)):
        points.add(frozenset(j for j, (_, a) in enumerate(labels) if g not in a))
    images = {full}
    count = 0
    for s in short_subsets(full, 2):
        p = frozenset(labels[i][0] for i in s)
        c = frozenset(j for j, (_, a) in enumerate(labels) if not p <= a)
        assert s <= c < full and any(s <= row <= c for row in points)
        images.add(c)
        count += 1
    assert len(images) == 2+len(tags)
    print("rank 2 direct short intervals", count, "image incl full", len(images))


def schedule(k):
    sizes = []
    u = k-1
    while u:
        v = (u-1)//2
        sizes.append(u-v)
        u = v
    assert sum(sizes) == k-1 and len(sizes) == k.bit_length()-1
    return sizes


def multiset_trials():
    # Each orientation on four named tags, including nonedges, with
    # repeated occurrences. Use all beaten tags in each holder. A
    # smaller holder can only help the avoidance test here.
    edges = list(combinations(range(4), 2))
    total = 0
    for directions in product((-1, 0, 1), repeat=len(edges)):
        beats = [set() for _ in range(4)]
        for (a, b), direction in zip(edges, directions):
            if direction > 0:
                beats[a].add(b)
            if direction < 0:
                beats[b].add(a)
        for counts in product(range(3), repeat=4):
            u = [t for t, c in enumerate(counts) for _ in range(c)]
            if not u:
                continue
            p = set(u)
            for q in schedule(len(u)+1):
                candidates = [(g, [j for j, t in enumerate(u) if g not in beats[t]])
                              for g in set(u)]
                g, group = max(candidates, key=lambda item: len(item[1]))
                assert g in p and len(group) >= q
                away = set().union(*(beats[u[j]] for j in group[:q]))
                assert g not in away
                u = [t for j, t in enumerate(u) if j not in group[:q]]
            assert not u
            total += 1
    print("multisets on four tags, all asymmetric relations", total)


def bounds(k):
    sizes = schedule(k)
    d = 1
    for q in sizes:
        n = (k-1)*q
        p = Fraction(1, 2*n)
        assert p*(1-p)**n >= Fraction(1, 4*n)
        d *= 4*n
    batches = 2*k*k*(k-1)*(k-1).bit_length()+1
    print("rank", k, "groups", sizes, "batches", batches)
    print("  fractional", d+2, "integral", d*batches+2, "target", 2**k)
    return d+2, d*batches+2


if __name__ == "__main__":
    assert __debug__
    for rank in (2, 3):
        tags_and_holders(rank)
    all_small_intervals()
    multiset_trials()
    assert bounds(53)[0] < 2**53
    assert bounds(93)[1] < 2**93
