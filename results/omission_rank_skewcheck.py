"""Direct A040 checks for the stationary pair test. Python 3.11+, assertions on."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def bits(x):
    return [1 << j for j in range(x.bit_length()) if x >> j & 1]


def sample():
    old = [s for s in range(32) if s.bit_count() == 3]
    w = dict(zip(old, (1, 1, 8, 4, 1, 16, 16, 8, 2, 4), strict=True))
    for s in range(32, 128):
        if s.bit_count() != 3:
            continue
        fresh = s & 96
        w[s] = s-96 if fresh == 96 and s-96 in (8, 16) else min(bits(fresh))
    pi = {5: 2, 6: 3, 10: 3, 17: 2, 18: 1, 24: 4}
    return w, pi


def verify(w, pi):
    n = 7
    pairs = [s for s in range(128) if s.bit_count() == 2]
    assert len(w) == comb(n, 3)
    assert all(a in bits(s) and s.bit_count() == 3 for s, a in w.items())
    # Exact transition balance and reachability from every pair.
    assert set(pi) <= set(pairs) and min(pi.values()) > 0 and sum(pi.values()) == 15
    incoming = Counter()
    graph = {}
    for a in pairs:
        moves = [a+i-w[a+i] for i in bits(127-a)]
        graph[a] = set(moves)
        for b in moves:
            incoming[b] += pi.get(a, 0)
    for a in pairs:
        assert incoming[a] == 5*pi.get(a, 0)
        reach = {a}
        for _ in pairs:
            reach.update(set().union(*(graph[b] for b in reach)))
        assert set(pi) <= reach
    print('stationary', pi, 'on', len(pairs), 'states, unique')
    k, f, rows = [], [], []
    for x in range(128):
        y = 0
        for s, a in w.items():
            if s & x == s:
                y |= a
        k.append(y)
        f.append(x | int(x & 120 == 120))
        c = sum(1 << (7+j) for j, a in enumerate(pairs) if a & f[x] == a)
        rows.append(y | c)
        for i in bits(x):
            assert not k[x-i] & ~y and not f[x-i] & ~f[x]
        assert not y & ~x and (x-y).bit_count() <= 2 and x & f[x] == x
    groups = Counter(zip(k, f, strict=True))
    same = [(x, y) for x, y in combinations(range(128), 2)
            if k[x] == k[y] and f[x] == f[y]]
    assert same == [(120, 121), (124, 125)]
    print('equal pairs', same, 'distinct', len(groups))
    total = sum(p for _, y in groups for a, p in pi.items() if a & y == a)
    assert total == 478
    print('expectation', Fraction(total, 15), 'target', 32)
    # Symmetry of all choices of a proper part of C of each size.
    # r=21 means all of C. Any smaller r outputs no members of C.
    def h(r, x):
        if r == len(pairs):
            return rows[x]
        return k[x] if r+x.bit_count() > len(pairs)+1 else 0
    image = set()
    for r in range(len(pairs)+1):
        for x in range(128):
            y = h(r, x)
            assert not (y & 127) & ~x and (r == len(pairs) or y < 128)
            assert all(not h(r, x-i) & ~y for i in bits(x))
            assert not r or not h(r-1, x) & ~y
            assert r+x.bit_count()-y.bit_count() <= len(pairs)+1
            assert bool(y) == (r+x.bit_count() > len(pairs)+1)
            image.add(y)
    assert all(rows[a] == 1 << (7+j) for j, a in enumerate(pairs))
    counts = {a: sum(bool(y & rows[a]) for y in image) for a in pairs}
    assert sum(counts[a]*p for a, p in pi.items()) == total
    assert all(counts[a] == sum(a & y == a for _, y in groups) for a in pairs)
    print('actual rows including empty', len(image), 'proper', len(image)-1,
          'marker frequencies', dict(sorted(Counter(counts.values()).items())))
    print('support', {a: counts[a] for a in pi})
    print('outside frequencies', [sum(bool(y & i) for y in image) for i in bits(127)])
    assert len(image) >= 64 and max(counts.values()) >= 32
    for t in (1, 2, 5, 40):
        # Exact arithmetic on the proven product formula, not a table of that size.
        assert Fraction(total, 15)**t == Fraction(239, 240)**t * 32**t


if __name__ == '__main__':
    verify(*sample())
