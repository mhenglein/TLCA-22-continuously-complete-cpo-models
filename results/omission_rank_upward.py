"""Check arbitrary upward restrictions at two losses."""
from collections import Counter
from itertools import combinations

from chain_control import contractions
from omission_rank_two import bits, upsets


def selector(h, wins):
    """Construct the proposed family and check its properties directly."""
    full = len(h) - 1
    good = {x for x in range(len(h)) if all(i & x or v & x for i, v in wins.items())}
    mult = Counter(h[x] for x in good)
    dup = {x for x in good if mult[h[x]] > 1}
    s = {x for x in good if not any(x & y == x for y in dup)}
    s.update(x for x in range(len(h)) if any(x | y == full for y in dup))
    assert len({h[x] for x in s}) == len(s) >= len(h)//2
    assert all(x | i in s for x in s for i in wins)
    assert all(x in s or full ^ x in s for x in range(len(h)))
    return sorted(dup), len(s)


def small(n):
    labels = bits(n)
    pairs = [a | b for a, b in combinations(labels, 2)]
    families = upsets(n)
    counts = Counter()
    for h in contractions(n):
        if any((x ^ y).bit_count() > 2 for x, y in enumerate(h)):
            continue
        assert sum(sum(bool(i & y) for y in set(h))*8 < 1 << n for i in labels) <= 2
        wins = dict.fromkeys(labels, 0)
        for p in pairs:
            if h[p]:
                w = h[p] & -h[p]
                wins[w] |= p ^ w
        empty = [p for p in pairs if not h[p]]
        common = all(wins[p & -p] & wins[p ^ (p & -p)] for p in empty)
        if common:
            selector(h, wins)
            for f in families:
                assert 2*len({h[x] for x in f}) >= len(f)
        else:
            u = {x for x in range(len(h)) if any(p & x == p for p in empty)}
            for f in families:
                assert 4*len({h[x] for x in f & u}) >= len(f)
        counts[common] += 1
    assert sum(counts.values()) == {2: 9, 3: 215, 4: 144464}[n]
    print("Labels", n, "common", counts[True], "other", counts[False],
          "upward tests", sum(counts.values()) * len(families))


def multiple():
    wins = dict(zip(bits(6), (36, 40, 34, 33, 15, 16), strict=True))
    h = [sum(i for i, mask in wins.items() if i & x and mask & x) for x in range(64)]
    dup, size = selector(h, wins)
    assert dup == [19, 28]
    print("Six labels, duplicate inputs", dup, "selector size", size)


if __name__ == "__main__":
    multiple()
    for size in range(2, 5):
        small(size)
