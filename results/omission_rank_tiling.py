"""A040. Direct counts, upper endpoints of input trees, and two tournament tests."""
from collections import Counter
from itertools import combinations, permutations
from random import Random

from chain_control import contractions


def bits(x):
    while x:
        i = x & -x
        yield i
        x -= i


def counts(h, d):
    v = len(h) - 1
    k = v.bit_count() - d
    rows = {y for x, y in enumerate(h) if x.bit_count() > d}
    low = [r for r in rows if not any(s != r and s & r == s for s in rows)]
    success = [r for r in low if sum(y & r == r for y in rows) >= 1 << (k - 1)]
    if d <= 2 or k <= 4 or all(r.bit_count() >= d for r in low):
        for b in combinations(bits(v), k - 1):
            assert any(not r & sum(b) for r in success)
    assert all(r in success for r in low if r.bit_count() >= d)
    return len(low) - len(success)


def subtrees(h, available, x, depth):
    """Yield the all-absent leaf first. All returned endpoint values are distinct."""
    if not depth:
        yield (h[x],)
        return
    for i in bits(available):
        for left in subtrees(h, available ^ i, x ^ i, depth - 1):
            for right in subtrees(h, available ^ i, x, depth - 1):
                if not set(left).intersection(right):
                    yield left + right


def common(h, k):
    v = len(h) - 1
    todo = [sum(b) for b in combinations(bits(v), k - 1)]
    for i in bits(v):
        if next(subtrees(h, v ^ i, v ^ i, k - 1), None) is None:
            continue
        for rows in subtrees(h, v ^ i, v, k - 1):
            d = rows[0]
            if d & i and all(d & y == d for y in rows):
                # Every negative leaf omits i, all these positive leaves contain i.
                todo = [b for b in todo if b & d]
                if not todo:
                    return
                if all(b & i for b in todo):
                    break
    raise AssertionError(todo)


def samples():
    random = Random(714206)
    for _ in range(80):
        h = [0] * 64
        for x in range(64):
            if x.bit_count() >= 3:
                h[x] = random.choice(list(bits(x)))
                for i in bits(x):
                    h[x] |= h[x ^ i]
                    if random.randrange(5) == 0:
                        h[x] |= i
        yield h


def offsets(m):
    return {i * i % m for i in range(1, m)}


def tournament(m):
    beats = [sum(1 << ((j + a) % m) for a in offsets(m)) for j in range(m)]
    assert all((u & v).bit_count() == (m - 3) // 4 for u, v in combinations(beats, 2))
    h = [sum(1 << j for j in range(m) if x >> j & 1 and beats[j] & x)
         for x in range(1 << m)]
    assert all((x ^ y).bit_count() <= 1 for x, y in enumerate(h))
    return h, beats


def duplicate(h, order):
    v = len(h) - 1
    k = len(order) - 1
    leaves = []
    for yes in range(1 << k):
        x = v
        asked = 0
        for step in range(k):
            i = next(i for i in order if h[x] & i and not asked & i)
            asked |= i
            if not yes >> step & 1:
                x ^= i
        leaves.append((yes.bit_count(), h[x]))
    seen = set()
    for s, y in sorted(leaves):
        if y in seen:
            return s
        seen.add(y)
    raise AssertionError(order)


def points(beats):
    # At k=3 take C_i to be i and its victims, C_ij their union.
    v = 127
    c = {1 << j: (1 << j) | beats[j] for j in range(7)}
    y = list(range(v + 1))
    for i in bits(v):
        y[v ^ i] = v ^ c[i]
    for i, j in combinations(bits(v), 2):
        u = c[i] | c[j]
        assert u != v
        e = c[i] if c[i] & j else c[j]
        assert i | j == e & (i | j) and not e & ~u
        y[v ^ i ^ j] = v ^ e
        assert len({y[v], y[v ^ i], y[v ^ j], y[v ^ i ^ j]}) < 4
    witness = next(subtrees(y, v, v, 3))
    assert len(set(witness)) == 8
    print("k=3 interval selection, eight leaf values", witness)


def sharp():
    for d in range(2, 6):
        r = ((1 << (d - 1)) - 1) << 4
        for k in range(3, 8):
            h = []
            for x in range(1 << (k + d)):
                y = x & ~(r | 15)
                if (r | 3) & x == r | 3:
                    y |= r
                for a, b in [(1, 4), (1, 8), (2, 4), (2, 8), (4, 8)]:
                    if x & a and x & b:
                        y |= a
                if x.bit_count() <= d:
                    y = 0
                assert not y & ~x and (x ^ y).bit_count() <= d
                assert all(not h[x ^ i] & ~y for i in bits(x))
                h.append(y)
            rows = set(h) - {0}
            assert {z for z in rows if z & r == z} == {r}
            assert sum(y & r == r for y in rows) == 3 << (k - 3)
    print("size threshold d=2..5, k=3..7, examples=20")


def main():
    sizes = Counter()
    bad = 0
    for m in range(1, 5):
        for h in contractions(m):
            d = max((x ^ y).bit_count() for x, y in enumerate(h))
            for loss in range(d, m):
                bad += counts(h, loss)
                sizes[m] += 1
    print("positive-rank (map,loss) cases", sorted(sizes.items()), "unsuccessful rows", bad)
    bad = 0
    for h in samples():
        bad += counts(h, 2)
        common(h, 4)
    print("k=4, d=2, common positive subtrees 80/80, unsuccessful rows", bad)
    sharp()
    h, a = tournament(7)
    points(a)
    run = Counter(duplicate(h, (1,) + p) for p in permutations(bits(126)))
    assert run == {1: 630, 3: 90}
    print("greedy failures at seven labels", sorted(run.items()))
    h, a = tournament(11)
    for i, j in combinations(range(11), 2):
        pair = (1 << i) | (1 << j)
        assert all(h[pair | b] == pair for b in bits(a[i] & a[j]))
    print("fixed positive-branch obstruction on every pair at eleven labels")


if __name__ == "__main__":
    main()
