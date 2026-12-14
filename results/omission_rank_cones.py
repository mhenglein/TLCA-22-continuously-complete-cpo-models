"""Integral checks for simultaneous bounds on upward families.

The first test uses pairs (minimal trigger, winner), two empty masks and
one or two packings, all mixtures equiprobable. Bit 0 names the first label.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb

from chain_control import contractions

TABLE = (((11, 1, 13, 4, 14, 2), (9, 10), ((0, 11, 13, 14, 15),)),
 ((7, 1, 11, 1, 13, 4, 14, 2), (9, 10), ((0, 11, 13, 14, 15),)),
 ((7, 1, 11, 2, 13, 8, 14, 4), (6, 9), ((9, 11, 14, 15), (6, 7, 13, 15))),
 ((7, 1, 11, 8, 12, 4), (3, 6), ((0, 7, 11, 14, 15),)),
 ((7, 1, 9, 8, 12, 4), (3, 6), ((0, 7, 11, 14, 15),)),
 ((6, 2, 10, 8, 12, 4), (3, 5), ((0, 7, 11, 13, 15),)),
 ((7, 1, 9, 8, 10, 2, 12, 4), (3, 5), ((7, 8, 11, 13, 14, 15),)),
 ((6, 2, 9, 1, 10, 8, 12, 4), (3, 5), ((7, 8, 11, 12, 13, 14, 15),)),
 ((5, 1, 6, 2, 9, 1, 10, 8, 12, 4), (3, 4), ((2, 7, 10, 11, 12, 13, 14, 15),)),
 ((5, 1, 6, 2, 9, 8, 10, 8, 12, 4), (3, 4), ((1, 6, 7, 11, 12, 13, 14, 15),)),
 ((3, 1, 5, 1, 6, 2, 9, 1, 10, 8, 12, 4), (2, 4), ((0, 6, 7, 10, 11, 12, 13, 14, 15),)),
 ((3, 1, 5, 1, 6, 2, 9, 8, 10, 2, 12, 4),
  (1, 4),
  ((0, 5, 7, 9, 10, 11, 12, 13, 14, 15),)),
 ((3, 1, 5, 4, 6, 2, 8, 8), (1, 2), ((0, 3, 5, 6, 7, 8, 11, 13, 14, 15),)))


def upsets(n):
    families = [frozenset(), frozenset({0})]
    for i in range(n):
        families = [a.union(x | 1 << i for x in b)
                    for a in families for b in families if a <= b]
    return families


def rule_map(rules, labels):
    assert all(b in labels and b & t for t, b in rules)
    return tuple(sum({b for t, b in rules if not t & ~x}) for x in range(16))


def certificates():
    labels = (1, 2, 4, 8)
    cube = range(16)
    cones = [{y for y in cube if not x & ~y} for x in cube]
    families = upsets(4)
    assert len(families) == 168
    certified = set()
    for rule_list, bases, packings in TABLE:
        rules = list(zip(rule_list[::2], rule_list[1::2], strict=True))
        h = rule_map(rules, labels)
        assert all(not h[p] for p in bases)
        for s in packings:
            assert len(s) == len(set(s))
            assert all(h[x] & ~y or h[y] & ~x for x in s for y in s if x < y)
        for f in families:
            count = sum(len(f.intersection(s)) for s in packings)
            required = sum(len(f & cones[p]) for p in bases)
            assert count*len(bases) >= required*len(packings)
        for pi in permutations(labels):
            perm = [sum(j for i, j in zip(labels, pi, strict=True) if i & x) for x in cube]
            certified.add(rule_map([(perm[x], perm[i]) for x, i in rules], labels))

    n = 0
    remaining = set()
    for f in families:
        if 0 in f:
            continue
        triggers = sorted(x for x in f if all(x ^ b not in f for b in labels if x & b))
        for wins in product(*[[i for i in labels if i & x] for x in triggers]):
            n += 1
            h = rule_map(list(zip(triggers, wins, strict=True)), labels)
            if any(not h[p] and all(h[p | i] & i for i in labels if not i & p) for p in cube):
                continue
            remaining.add(h)
    assert remaining == certified
    print(len(families), 'upward families,', n, 'minimal winner tables')
    print(len(remaining), 'without a single empty cone packing,', len(TABLE), 'certificates')


def spectral(n):
    families = upsets(n)
    size = 1 << n
    cube = range(size)
    count = 0
    for u in families:
        if not all(((size-1) ^ x) not in u if x in u else ((size-1) ^ x) in u for x in cube):
            continue
        count += 1
        weights = Counter()
        for a in range(1, size):
            coeff = sum((1 if x in u else -1)*(-1)**((x & a).bit_count()) for x in cube)
            weights[a & -a] += coeff**2
        assert sum(weights.values()) == size**2
        demand = [sum(w for i, w in weights.items() if x & i) for x in cube]
        for f in families:
            assert len(u & f)*size**2 >= sum(demand[x] for x in f)
    print(n, 'labels,', count, 'maximal intersecting families,', len(families), 'upsets')


def tails(n):
    masks = range(1 << n)
    seen = set()
    count = 0
    for h in contractions(n):
        loss = max((x ^ h[x]).bit_count() for x in masks)
        if loss > 2:
            continue
        count += 1
        rows = frozenset(h)
        if (loss, rows) in seen:
            continue
        seen.add((loss, rows))
        k = n-loss
        for j in range(k+1):
            assert sum(y.bit_count() >= j for y in rows) >= sum(comb(k, r) for r in range(j, k+1))
        high = 0
        for i in range(n):
            sizes = [y.bit_count() for y in rows if y & (1 << i)]
            if all(sum(s >= j for s in sizes) >= sum(comb(k-1, r) for r in range(j-1, k))
                   for j in range(1, k+1)):
                high += 1
        assert high >= k
    print(n, 'labels,', count, 'maps losing at most two,', len(seen), 'loss and image pairs')


def obstruction():
    labels = (1, 2, 4, 8)
    h = rule_map([(3, 2), (5, 1), (6, 4), (9, 1), (10, 8), (12, 8)], labels)

    def leaves(yes, no):
        if yes & ~h[15 ^ no]:
            return []
        if (yes | no).bit_count() == 3:
            return [(no,)]
        ans = []
        for i in labels:
            if (yes | no) & i:
                continue
            for a, b in product(leaves(yes | i, no), leaves(yes, no | i)):
                ans.append(a+b)
        return ans

    def discrepancy(t):
        assert len(t) == 8 and len(set(t)) == 8
        assert sorted(x.bit_count() for x in t) == [0, 1, 1, 1, 2, 2, 2, 3]
        assert t[-1].bit_count() == 3
        c = {1: 5, 3: 2, 5: -3, 9: -3, 12: 1}
        return sum(v*((s in t)-(s & ~t[-1] == 0)) for s, v in c.items())

    counts = Counter(map(discrepancy, leaves(0, 0)))
    assert counts == {-1: 32}
    print('Full tree discrepancy and multiplicity', sorted(counts.items()))


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y-1) & x


def marked(n):
    """Check (6) for every tournament and admissible marked subset."""
    v = (1 << n)-1
    labels = list(bits(v))
    cases = comparisons = 0
    for wins in product(*combinations(labels, 2)):
        beat = {i: 0 for i in labels}
        for (a, b), w in zip(combinations(labels, 2), wins, strict=True):
            beat[w] |= a ^ b ^ w
        good = {x for x in range(v+1) if all(x & beat[i] for i in bits(v ^ x))}
        for j in range(1, v+1):
            o = v ^ j
            if any(not beat[i] & j for i in bits(o)):
                continue
            cases += 1
            size = 1 << o.bit_count()
            alpha = {i: size >> (1 + (o & beat[i]).bit_count()) for i in bits(o)}

            def works(p, b):
                return all(beat[i] & p & b for i in bits(b & ~p))

            for p in subsets(j):
                comparisons += 1
                left = sum((p | z) in good for z in subsets(o)) if p else 0
                right = (size-sum(alpha.values()))*works(p, j)
                right += sum(w for i, w in alpha.items() if works(p, j & beat[i]))
                assert left >= right
    print(n, 'labels,', cases, 'marked tournaments,', comparisons, 'slice comparisons')


if __name__ == '__main__':
    assert __debug__
    certificates()
    for m in range(1, 6):
        spectral(m)
    for m in range(1, 5):
        tails(m)
    obstruction()
    for m in range(1, 6):
        marked(m)
