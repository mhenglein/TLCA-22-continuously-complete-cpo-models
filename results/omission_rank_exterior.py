"""A040. Finite algebra controls over GF(2), independent of selector existence."""
from math import comb
from random import Random


def labels(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def products(u, k):
    # Bit j of a row indexes the exterior monomial with label mask j.
    valid = [sum(1 << j for j in range(1 << k) if not j >> i & 1)
             for i in range(k)]
    result = [1]
    for column in u:
        extended = []
        for old in result:
            v = old
            for i in labels(column):
                v ^= (old & valid[i]) << (1 << i)
            extended.append(v)
        result.extend(extended)
    return result


def degree(k, r):
    return sum(1 << i for i in range(1 << k) if i.bit_count() == r)


def even_equations(rng):
    count = 0
    for k in (2, 4, 6, 8):
        all_indices = (1 << k) - 1
        for _ in range(4):
            u = [rng.randrange(1 << k) for i in range(k+2)]
            for row in products(u, k):
                c = row >> all_indices
                pairs = [[0 if i == j else (1 << i) | (1 << j)
                          for j in range(k)] for i in range(k)]
                omega = [sum(((row >> p) & 1) << i
                             for i, p in enumerate(line) if p) for line in pairs]
                dual = [sum(((row >> (all_indices ^ p)) & 1) << i
                            for i, p in enumerate(line) if p) for line in pairs]
                for i, x in enumerate(dual):
                    for j, y in enumerate(omega):
                        assert (x & y).bit_count() % 2 == c * (i == j)
                count += 1
    print("B times Omega, including singular cases", count)


def examples(k, d, rng):
    m = k + d
    n = k + 2*d - 4
    big = k + n
    r = big // 2
    v = (1 << m) - 1
    full = (1 << (m+n)) - 1
    edges = {3 << i for i in range(0, m - 1, 2)}
    delta = comb(k, 2) - len(edges) - k - 1
    assert delta > 0
    low = [y for y in range(v+1) if y.bit_count() < 2 or y in edges]
    high = [y for y in range(v+1) if y.bit_count() >= d+3]
    family = low + high
    u = [rng.randrange(1 << big) for _ in range(m+n)]
    while rank(u[:m]) < m or rank(u[m:]) < n or rank(u) < big:
        u = [rng.randrange(1 << big) for _ in range(m+n)]
    gs = products(u, big)
    middle = degree(big, r)
    # A superset of the possible point rows on d+r whenever the given
    # clique condition and reset to full above d+2 hold.
    point = rank(gs[y | (z << m)] & middle for z in range(1 << n)
                 for y in (low if z.bit_count() >= r-2 else high))
    colors = rank(gs[full ^ (y | (z << m))] & middle
                  for z in range(1 << n) for y in family)
    whole = rank(gs[y | (z << m)] for z in range(1 << n) for y in family)
    assert max(point, colors) <= comb(big, r) - delta
    assert whole <= (1 << big) - delta
    print("synthetic k d", k, d, "middle ranks", point, colors, "of", comb(big, r),
          "full", whole, "of", 1 << big, "minimum defect", delta)


if __name__ == '__main__':
    rng = Random(142207)
    even_equations(rng)
    for k, d in [(5, 1), (6, 1), (5, 2), (6, 2)]:
        examples(k, d, rng)
