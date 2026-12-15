"""Exact three-position list cover. Python 3.12.4, units of 1/91."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

POSITIONS = range(3)
ACTIONS = range(16)
LETTERS = range(256)
FULL = (1 << 256) - 1
DENOM = 91


def prev(i):
    return (i - 1) % 3


def succ(i):
    return (i + 1) % 3


def guess(i, x, j):
    assert i != j
    return x & 15 if j == prev(i) else x >> 4


def t(i, a, j):
    assert i != j
    return a & 1 if j == prev(i) else (a >> 1) & 1


def action(i, x):
    p, s = prev(i), succ(i)
    left, right = guess(i, x, p), guess(i, x, s)
    bits = (t(p, left, i) ^ (i > p), t(s, right, i) ^ (i > s),
            ((left >> 2) & 1) ^ (i == 0), ((right >> 3) & 1) ^ (i == 0))
    return sum(b << n for n, b in enumerate(bits))


def certificate():
    def row(i, j, first, second):
        masks = [FULL] * 3
        masks[i] = FULL ^ sum(1 << x for x in first)
        masks[j] = FULL ^ sum(1 << x for x in second)
        return tuple(masks)

    for i, j in combinations(POSITIONS, 2):
        k = 3 - i - j
        for a in ACTIONS:
            yield row(i, j, (x for x in LETTERS if guess(i, x, k) == a),
                      (x for x in LETTERS if guess(j, x, k) == a)), 1
    for i, j in permutations(POSITIONS, 2):
        for a in ACTIONS:
            yield row(i, j, (x for x in LETTERS if action(i, x) == a),
                      (x for x in LETTERS if guess(j, x, i) != a
                       and t(i, guess(j, x, i), j) == t(i, a, j))), 1
    for active in range(7):
        weight = (91, 90, 74)[active.bit_count()]
        yield tuple(FULL if (active >> i) & 1 else 0 for i in POSITIONS), weight


def main():
    assert __debug__
    actions = [[action(i, x) for x in LETTERS] for i in POSITIONS]
    assert all(set(values) == set(ACTIONS) for values in actions)

    # One bit per unit of list weight. Intersections test simultaneous demands.
    rows = list(certificate())
    inside = [[0] * 256 for _ in POSITIONS]
    total = 0
    for masks, weight in rows:
        units = ((1 << weight) - 1) << total
        total += weight
        for i, mask in enumerate(masks):
            for x in LETTERS:
                if mask >> x & 1:
                    inside[i][x] |= units
    assert total == 727 and len({m for m, w in rows}) == len(rows) == 151
    print(f"lists {len(rows)}   units {total}   total {Fraction(total, DENOM)}")

    # Enumerate all completions except the ignored input at i.
    def forbidden(i, word):
        p, s = prev(i), succ(i)
        xs = LETTERS if word[p] is None else (word[p],)
        ys = LETTERS if word[s] is None else (word[s],)
        return {actions[p][x] + 16 * actions[s][y] for x, y in product(xs, ys)}

    hist = [Counter() for _ in range(4)]
    witnesses = {}
    for size in range(3):
        for active in combinations(POSITIONS, size):
            for letters in product(LETTERS, repeat=size):
                word = [None] * 3
                hit = (1 << total) - 1
                for i, x in zip(active, letters):
                    word[i] = x
                    hit &= inside[i][x]
                omitted = set()
                for i in POSITIONS:
                    if word[i] is None:
                        for x in forbidden(i, word):
                            omitted.add((i, x))
                            hit &= ~inside[i][x]
                assert len(omitted) == (3 - size) * 16 ** (2 - size)
                hist[size][hit.bit_count()] += 1
                if size == 1:
                    assert hit.bit_count() == DENOM
                    forced_absent = {(i, x) for i, x in product(POSITIONS, LETTERS)
                                     if not hit & inside[i][x]}
                    assert forced_absent == omitted
                    if active == (0,) and letters[0] in (0, 2):
                        witnesses[letters[0]] = forced_absent
    assert witnesses[0].isdisjoint(witnesses[2])

    # Full words have no omitted letters. Use the same incidence masks.
    full = [0] * (total + 1)
    for a, b in product(inside[0], inside[1]):
        prefix = a & b
        for c in inside[2]:
            full[(prefix & c).bit_count()] += 1
    hist[3].update({v: n for v, n in enumerate(full) if n})
    print(f"active   inputs   histogram (units: count) in units of 1/{DENOM}")
    for size, counts in enumerate(hist):
        assert counts.total() == (1, 3, 3, 1)[size] * 256 ** size
        assert min(counts) >= DENOM
        print(size, counts.total(), dict(sorted(counts.items())))
    print("all 768 singletons force exactly their 32 forbidden omissions")
    print("position 0 letters 0 and 2 force disjoint omissions")


if __name__ == "__main__":
    main()
