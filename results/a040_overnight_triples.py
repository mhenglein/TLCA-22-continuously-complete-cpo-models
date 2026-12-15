"""Checks for notes/2026-12-15-a040-triples.md, Python 3.12.4."""
from fractions import Fraction as F
from a040_overnight_shadow import clique_caps
from itertools import combinations
from functools import cache
from collections import Counter


def ksets(n):
    return [i for i in range(256) if i.bit_count() == n]


pairs, triples, fours, fives = map(ksets, range(2, 6))


def expand(m):
    while m:
        j = m & -m
        yield j.bit_length()-1
        m -= j


def contained(j, R):
    return sum(1 << i for i, u in enumerate(j) if u & R == u)


pairsets = [contained(pairs, R) for R in range(256)]
triplesets = [contained(triples, R) for R in range(256)]
allpairs = (1 << 28)-1


def greedy(V, cliques):
    """Construct an independent set, with no claim of optimality."""
    nb = [1 << i for i in range(56)]
    for Q in cliques:
        if Q & (Q-1):
            for i in expand(Q):
                nb[i] |= Q
    a = 0
    while V:
        low = 60
        for j in expand(V):
            d = (nb[j] & V).bit_count()
            if d < low:
                low, v = d, j
                if d == 1:
                    break
        a += 1
        V &= ~nb[v]
    return a


@cache
def pair_bounds(legal, U, locked):
    """Pair inputs forced to size <= 3, and all pair inputs."""
    three = [pairsets[triples[j]] & ~locked for j in expand(legal)]
    four = [pairsets[R] & ~locked for R in fours if R & U == U]
    V = allpairs
    for m in four:
        V &= ~m
    h = greedy(V, three)
    p = greedy(allpairs, three+four) if four else h
    return h, p


def prepare(x, b):
    # Legal three-element pair projections, new triple inputs,
    # legal four- and five-element triple projections.
    return (sum(1 << i for i, t in enumerate(triples) if t & b),
            sum(1 << i for i, t in enumerate(triples) if t >> x & 1 and not t & b),
            sum(1 << i for i, R in enumerate(fours+fives)
                if not R >> x & 1 or (R & b).bit_count() >= R.bit_count()-3))


prep = {(x, b): prepare(x, b) for x in range(7) for b in pairs if not b >> x & 1}
rows = [triplesets[R] for R in fours+fives]
full = (1 << len(rows))-1
quad = (1 << len(fours))-1


def test(n):
    # Lists at 0..n-1. Marked indices without a list at n..6.
    locked = sum(1 << i for i, p in enumerate(pairs) if p & (127 ^ ((1 << n)-1)))
    stats = Counter()

    def visit(B, U, common, legal, T, R):
        x = len(B)
        stats['nodes'] += 1
        u = U.bit_count()
        if u >= 3 and x >= 3:
            h, p = pair_bounds(legal, U, locked)
            need = 53 if n == 7 else 40
            done = h+p
            if done < need:
                costs = [rows[j] & T for j in expand(R)]
                tight = sum(bool(rows[j] & T) for j in expand(R & ~quad))
                done += max(0, greedy(T, costs)-tight)
            if done >= need and h >= (18 if n == 7 else 12):
                stats[x] += 1
                return
        if x == n:
            if u == 2:
                assert n < 7
                stats['two'] += 1
            elif u == 3:
                assert n == 7
                stats['three'] += 1
            else:
                assert n == 7 and u == 4 and not common
                assert done >= 40 and h >= 12
                stats['four'] += 1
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
          stats['two'], stats['three'], stats['four'])


def gain(m):
    def extra(L, U, H):
        return (m-4)*(L-1)+U+F(2*H, m-5)
    return min(extra(1, 38, 18), extra(2, 25, 12), extra(2, 26, 10),
               extra(3, 16, 0), extra(3, 15, 9), extra(4, 6, 0), extra(5, 0, 0))


def main():
    assert max(clique_caps((3, 4))[:14]) <= 19
    assert max(clique_caps((3, 4))[:15]) <= 25
    assert clique_caps((4,))[12] <= 5
    print('Lists, prefixes, closed by length 3..7, remaining at union 2, 3, 4')
    for n in (4, 5, 6, 7):
        test(n)
    print('m, gain beyond p in units of g')
    for m in range(14, 23):
        print(m, gain(m))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
