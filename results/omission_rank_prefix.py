"""A040. Exact controls for summing at the first equality, Python 3.11+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial
from random import Random


def bits(x):
    while x:
        y = x & -x
        yield y
        x -= y


def threshold(e, first):
    # Compare the squared bounds so that even half-integer exponents are exact.
    h = e + 1
    while True:
        for j in range(1, e+1):
            power = 4*j-2 if first else {1: 2, 2: 6, 3: 10, 4: 18}.get(j, 7*j-5)
            if ((h-e) * comb(h, j))**2 < (h * comb(e, j))**2 << power:
                break
        else:
            return h
        h += 1


def profile(h, n, rng, restricted):
    u = (1 << h) - 1
    l = [1] * (1 << h)
    for i in range(1, 1 << h):
        l[i] = min(h - 1, n, max(l[i ^ t] for t in bits(i)) + rng.randrange(2))
    out = [0] * (1 << (h+n))
    for x in range(len(out)):
        if x.bit_count() < h:
            continue
        i = u & ~x
        out[x] = x if (x >> h).bit_count() > l[i] else x & u
        if restricted and x.bit_count() == h and out[x] <= u:
            out[x] = rng.choice(list(bits(out[x])))
        assert out[x] and all(not out[x ^ j] & ~out[x] for j in bits(x))
    return out


def check(out, h, n):
    u = (1 << h) - 1
    rows = set(out) - {0}
    loss = {}
    miss = {}
    for i in range(u+1):
        lift = [out[(u ^ i) | (z << h)] for z in range(1 << n)]
        loss[i] = max((z ^ (y >> h)).bit_count() for z, y in enumerate(lift))
        if loss[i] == i.bit_count():
            miss[i] = max(h-y.bit_count() for z, y in enumerate(lift)
                          if y <= u and z.bit_count() == loss[i])
    if not loss[0]:
        assert sum(y & out[u] == out[u] for y in rows) >= 1 << n
        return 0, False

    ways = {0: 1}
    weights = {}
    for i in range(1, u):
        w = sum(ways[i ^ t] for t in bits(i))
        if loss[i] == i.bit_count() and w:
            weights[i] = Q(w, factorial(i.bit_count()))
            w = 0
        ways[i] = w
    seen = Counter()
    for order in permutations(bits(u)):
        i = 0
        for t in order:
            i |= t
            if loss[i] == i.bit_count():
                seen[i] += 1
                break
        else:
            raise AssertionError(order)
    assert {i: Q(f, factorial(h)) for i, f in seen.items()} == {
        i: p / comb(h, i.bit_count()) for i, p in weights.items()}
    value = Q()
    for i, p in weights.items():
        j = i.bit_count()
        # n=4. At loss four at least one of the 16 values is attained.
        aj = {1: Q(1, 2), 2: Q(1, 8), 3: Q(1, 32), 4: Q(1, 16)}[j]
        b = miss[i]
        value += p * aj * (h-b) / (h * comb(b, j))
    direct = sum((y & u).bit_count() for y in rows)
    assert value * h * (1 << n) <= direct
    return len({i.bit_count() for i in seen}), value >= 1


if __name__ == '__main__':
    assert threshold(3, False) == 9
    for e in (1, 2, 3, 4, 5, 8, 16, 32, 64):
        print("e, sufficient h, first-failure h", e, threshold(e, False), threshold(e, True))
    rng = Random(1741215)
    for h in range(3, 8):
        results = [check(profile(h, 4, rng, j % 2), h, 4) for j in range(64)]
        print("h", h, "stopping sizes", sorted(Counter(j for j, _ in results).items()),
              "certified", sum(j == 0 or good for j, good in results))
