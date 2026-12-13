"""Finite controls for the two new gaps. Only Python's standard library."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def masks(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]


def check(n, r, images):
    full = (1 << n) - 1
    assert set(images) == {s for s in range(full + 1) if s.bit_count() < r}
    for s, v in images.items():
        assert s & v == s and v != full and v | full == full
        for i in masks(n, 1):
            if i & s:
                assert images[s ^ i] & v == images[s ^ i]
    return len(set(images.values()))


def rank_four():
    """Enumerate all normalized tables for five labels, including top choices."""
    full = 31
    pairs = masks(5, 2)
    triples = masks(5, 3)
    single = masks(5, 1)
    sub = [[i for i, p in enumerate(pairs) if p & t == p] for t in triples]
    options = [[p] + [t for t in triples if p & t == p] for p in pairs]

    @lru_cache(None)
    def complete(free, covered):
        # Each unresolved triple is itself or one of its two covering coatoms.
        # The histogram counts how many new (non-pair) triple values are used.
        if not free:
            return {0: int(covered == full)}
        t, cost = free[0]
        rest = free[1:]
        out = Counter()
        for j, n in complete(rest, covered).items():
            out[j + cost] += n
        for i in single:
            if not t & i:
                out.update(complete(rest, covered | i))
        return {j: n for j, n in out.items() if n}

    stats, count, feasible = Counter(), 0, 0
    for row in product(*options):
        count += 1
        free, covered = [], 0
        for t, (a, b, c) in zip(triples, sub):
            least = row[a] | row[b] | row[c]
            if least == full:
                break
            if least == t:
                # If a pair had t as value, assigning t adds no new output.
                # The flag records whether this choice costs a new output.
                free.append((t, int(t not in row)))
            else:
                covered |= full ^ least
        else:
            feasible += 1
            base = 11 + len(set(row))  # empty, atoms, coatoms, pair values
            for extra, n in complete(tuple(free), covered).items():
                if n:
                    stats[base + extra] += n
    assert count == 4**10 and min(stats) >= 15
    print("4/5 pair assignments", count, "admit some extension", feasible)
    print("4/5 all five coatoms required", sum(stats.values()), "by size", sorted(stats.items()))


def six_labels():
    # Six labels. At least 4 incident outputs per label, each supported on
    # at most 3. Eight outputs would all need support from three endpoints.
    # Count the cheapest graphs meeting this condition independently.
    edges = masks(6, 2)
    hist = Counter()
    for k in range(1, 4):
        for block in combinations(edges, k):
            union = 0
            for e in block:
                union |= e
            if union.bit_count() == 3:
                hist[k] += 1
    assert 8 * min(hist) > len(edges)
    print("5/6 edge sets on three endpoints", sorted(hist.items()),
          "eight need", 8 * min(hist), "have", len(edges))


def controls():
    for r in range(2, 10):
        n = r + 1
        full = (1 << n) - 1
        inputs = [u for u in range(full + 1) if u.bit_count() < r]
        # Include a fixed extra label. This realizes equality before reduction.
        assert check(n, r, {u: u | 1 for u in inputs}) == 2**r - 1
        if r == 2:
            print("arity", r, "fixed-core size", 3, "no normalized tournament with three labels")
            continue
        # Orient all pairs by numerical order, reversing the extreme pair.
        # For inputs of size at least two, add an outside label if it wins
        # against every other outside label. All coatoms occur.
        def value(s):
            if s.bit_count() < 2:
                return s
            absent = [i for i in range(n) if not s & (1 << i)]
            for i in absent:
                if all((i < j) != ({i, j} == {0, n - 1}) for j in absent if j != i):
                    return s | (1 << i)
            return s

        row = {s: value(s) for s in inputs}
        size = check(n, r, row)
        assert set(masks(n, n - 1)) <= set(row.values())
        assert size >= 2**r - 1
        print("arity", r, "fixed-core size", 2**r - 1, "tournament size", size)

    inputs = [s for s in range(1024) if s.bit_count() < 5]
    row = {s: s if s.bit_count() < 2 else (s | 31) for s in inputs}
    size = check(10, 5, row)
    small = {v for s, v in row.items() if s.bit_count() <= 2}
    restricted = {v for s, v in row.items() if s.bit_count() <= 2 and not s & ~31}
    assert len(restricted) == 7 and len(small) == 27
    print("restricted / all inputs through pairs", len(restricted), len(small), "full image", size)


if __name__ == "__main__":
    rank_four()
    six_labels()
    controls()
