"""An exact list cover for four positions and its failure on a repeated position.

Run with Python 3.12.4 and assertions enabled. All masses in units of 1/128.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

POSITIONS = range(4)
LETTERS = range(8)
DENOM = 128

# Four list masks and a coefficient. Each of the 32 rotations carries
# that coefficient, including repeated images. No optimizer is needed.
CERTIFICATE = (
    ((0, 0, 0, 0), 4),
    ((0, 0, 0, 255), 4),
    ((255, 255, 153, 153), 1),
    ((85, 255, 34, 34), 11),
    ((255, 85, 17, 238), 2),
    ((34, 254, 200, 12), 10),
    ((221, 119, 174, 95), 1),
    ((17, 255, 51, 207), 4),
    ((255, 102, 255, 24), 1),
    ((230, 191, 251, 228), 1),
    ((221, 187, 255, 162), 11),
    ((252, 171, 95, 175), 1),
    ((181, 255, 114, 223), 5),
    ((255, 85, 17, 68), 3),
    ((255, 96, 245, 250), 3),
)


def read(i, x, j):
    assert i != j
    return (x >> (j - int(j > i))) & 1


def encode(i, a):
    return sum(a[j] << (j - int(j > i)) for j in POSITIONS if i != j)


def action(i, x):
    return read(i, x, i ^ 1) ^ (i % 2)


def label(i, x):
    return 1 << (8 * i + x)


def transformations():
    for swap, r, s in product(range(2), range(4), range(4)):
        steps = (r, r, s, s)
        perm = [i ^ (2 * swap) ^ (steps[i] % 2) for i in POSITIONS]
        flips = [((i % 2 + steps[i]) // 2) % 2 for i in POSITIONS]
        images = []
        for i, x in product(POSITIONS, LETTERS):
            bits = {perm[j]: read(i, x, j) ^ flips[j] for j in POSITIONS if j != i}
            y = encode(perm[i], bits)
            assert action(perm[i], y) == action(i, x) ^ flips[i]
            images.append(label(perm[i], y))
        assert len(set(images)) == 32
        yield images


def make_cover():
    cover = Counter()
    for images in transformations():
        for masks, value in CERTIFICATE:
            row = sum(images[8 * i + x] for i, x in product(POSITIONS, LETTERS)
                      if (masks[i] >> x) & 1)
            cover[row] += value
    assert sum(cover.values()) == DENOM * 31 // 2
    return cover


def tests():
    # Generate every completion, delete every subset of positions, and
    # accumulate all forbidden replies separately across completions.
    forbidden = Counter()
    for word in product(LETTERS, repeat=4):
        actions = [action(i, word[i]) for i in POSITIONS]
        replies = [label(i, encode(i, actions)) for i in POSITIONS]
        for active in range(16):
            present = sum(label(i, word[i]) for i in POSITIONS if (active >> i) & 1)
            forbidden[present] |= sum(replies[i] for i in POSITIONS if not (active >> i) & 1)
    assert len(forbidden) == 9 ** 4
    return forbidden


def main():
    assert __debug__
    cover = make_cover()
    avoid = tests()

    def mass(present, absent):
        return sum(w for row, w in cover.items()
                   if row & present == present and not row & absent)

    print(f"lists {len(cover)}   total {Fraction(sum(cover.values()), DENOM)}")
    print(f"units of 1/{DENOM}")
    print("active   partials   min   at_min   max")
    for k in range(5):
        values = []
        for s, u in avoid.items():
            if s.bit_count() == k:
                assert (s & u) == 0
                assert u.bit_count() == ((4 - k) * (1 << (3 - k)) if k < 4 else 0)
                values.append(mass(s, u))
        print(k, len(values), min(values), values.count(min(values)), max(values))
        assert min(values) >= DENOM

    possible = []
    for x in (0, 1):
        s = label(0, x) | label(1, 0)
        extra = [j for j in range(32) if mass(s, avoid[s] | (1 << j)) >= DENOM]
        print(f"pair [{x}, 8]   units {mass(s, avoid[s])}   admissible omissions {extra}")
        assert sum(1 << j for j in extra) == avoid[s]
        possible.append(set(extra))
    assert not possible[0] & possible[1]
    print("common admissible omissions at [0, 1, 8]   0")


if __name__ == "__main__":
    main()
