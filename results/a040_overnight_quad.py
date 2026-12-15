"""Quadruple lists in notes/2026-12-15-a040-quad.md, Python 3.12.4."""
from collections import Counter
from itertools import combinations, permutations

from a040_overnight_triples import (pair_bounds, greedy, expand, prep, rows, pairs,
                                    quad, full)


def quad_count(B):
    # The first two or three lists may be chosen in either order.
    count = 10 if B else 0
    for i, j in permutations(range(len(B)), 2):
        if B[j] >> i & 1:
            continue
        count = 14
        for k, b in enumerate(B):
            if k not in (i, j) and b >> i & 1 == b >> j & 1 == 0:
                return 15
    return count


def test(n):
    # Lists at 0..n-1. Marked indices without a list at n..6.
    locked = sum(1 << i for i, p in enumerate(pairs) if p & (127 ^ ((1 << n)-1)))
    stats = Counter()

    def visit(B, U, common, legal, T, R):
        x = len(B)
        stats['nodes'] += 1
        u = U.bit_count()
        if x >= 3:
            h, p = pair_bounds(legal, U, locked)
            costs = [rows[j] & T for j in expand(R)]
            t = greedy(T, costs)
            if p+t > 42 or p+t+quad_count(B) > 52:
                stats[x] += 1
                return
        if x == n:
            tight = sum(bool(rows[j] & T) for j in expand(R & ~quad))
            if n < 7 and h >= 18 and h+p+max(0, t-tight) >= 50:
                stats['price'] += 1
                return
            if u == 2:
                assert n < 7 and n >= 4
            elif n in (3, 4):
                assert u == 3 and U < 1 << n
            else:
                assert n >= 6 and (u == 3 or u == 4 and not common)
                if n == 6:
                    assert not U >> 6 & 1
                    assert p+t+quad_count(B) == 52 and p == 17
            stats[10+u] += 1
            return
        # Relabel interchangeable unassigned list positions.
        prior = []
        for i, j in combinations(range(x+1, n), 2):
            if all((b >> i & 1) == (b >> j & 1) for b in B):
                prior.append((i, j))
        for b in pairs:
            if b >> x & 1 or any(b >> j & 1 and not (b >> i & 1) for i, j in prior):
                continue
            l, t, r = prep[x, b]
            visit(B+(b,), U | b, common & b, legal & l, T | t, R & r)

    visit((), 0, 255, (1 << 56)-1, 0, full)
    print(n, stats['nodes'], [stats[x] for x in range(3, 8)],
          stats['price'], stats[12], stats[13], stats[14])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    print('Lists, prefixes, pruned by length 3..7, price, open at union 2, 3, 4')
    for n in range(3, 8):
        test(n)
