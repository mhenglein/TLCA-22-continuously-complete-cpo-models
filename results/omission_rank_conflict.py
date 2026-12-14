"""Direct controls for A040, loss two. No search limits or random seed."""
from collections import Counter
from itertools import combinations, product


def bits(x):
    return [1 << j for j in range(x.bit_length()) if x >> j & 1]


def tournaments():
    labels = bits(63)
    pairs = list(combinations(labels, 2))
    totals = Counter()
    least = 64
    for choices in product((0, 1), repeat=len(pairs)):
        outs = dict.fromkeys(labels, 0)
        for edge, winner in zip(pairs, choices, strict=True):
            outs[edge[winner]] |= edge[1-winner]
        # Find a smallest nonempty vertex subset with no outgoing edge.
        last = next(sum(s) for t in range(1, 7) for s in combinations(labels, t)
                    if all(outs[i] & ~sum(s) == 0 for i in s))
        size = last.bit_count()
        totals[size] += 1
        if size == 1:
            continue
        if size == 3:
            image = {sum(i for i in labels if x & i and outs[i] & x)
                     for x in range(64) if x & last}
            assert len(image) >= 40
            continue
        assert size >= 4
        success = sum(all((outs[i] & ~x if i & x else outs[i] & x)
                          for i in labels) for x in range(64))
        assert success > 0
        least = min(least, success)
    assert sum(totals.values()) == 32768
    print("Six-vertex tournaments by size of last component", sorted(totals.items()))
    print("Last component size >= 4, minimum successful colourings", least)


def check(table):
    for x, y in enumerate(table):
        assert not y & ~x and (x ^ y).bit_count() <= 2
        assert all(not y & ~table[z] for z in range(len(table)) if not x & ~z)


def disjoint_pairs():
    k = [0 if x.bit_count() <= 1 or x in (12, 18) else x & ~1 for x in range(64)]
    check(k)
    pairs = [x for x in range(64) if x.bit_count() == 2 and not k[x]]
    assert pairs == [12, 18] and pairs[0] & pairs[1] == 0
    selected = [x for x in range(64) if any(x & e == e for e in pairs)]
    assert len(set(k)) == 32 and len({k[x] for x in selected}) == 15
    h = k+[y + 64*(x in selected) for x, y in enumerate(k)]
    check(h)
    h = [y if x.bit_count() >= 3 else 0 for x, y in enumerate(h)]
    check(h)
    rows = set(h)
    counts = [sum(bool(i & y) for y in rows) for i in bits(127)]
    assert len(rows) >= 32 and counts[-1] == 15 and max(counts) >= 16
    print("Two disjoint pairs", pairs, "guarded 15/16, full 32")
    print("Seven labels after reset, image", len(rows), "occurrences", counts)

if __name__ == "__main__":
    tournaments()
    disjoint_pairs()
