"""Check both union bounds directly, using integer arithmetic throughout."""

from collections import defaultdict
from itertools import combinations, product


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x


def verify(beaten, extra=(), tight=False):
    n = len(beaten)
    cube = range(1 << n)
    h = [sum(1 << i for i in range(n) if x >> i & 1 and x & beaten[i])
         for x in cube]
    for trigger, value in extra:
        assert value & ~trigger == 0
        for x in cube:
            if not trigger & ~x:
                h[x] |= value
    loss = [(x ^ v).bit_count() for x, v in enumerate(h)]
    d = max(loss)
    good = {x for x in cube if all(x >> i & 1 or x & beaten[i] for i in range(n))}
    # First allocate one unit to the lower endpoint. Then allocate uniformly
    # across each interval, setting each weight to the largest allocation there.
    hits = [defaultdict(list), defaultdict(list)]
    for x in good:
        hits[0][h[x]].append((x, 0))
        for p in subsets(h[x] ^ x):
            hits[1][p | h[x]].append((x, loss[x]))
    totals = []
    for points in hits:
        # r multiplied by 2^(2d), aggregated by union and sum of losses.
        v = defaultdict(lambda: defaultdict(int))
        for row in points.values():
            exponent = min(b for _, b in row)
            for (x, a), (y, b) in combinations(row, 2):
                v[x | y][loss[x] + loss[y]] += 2 << (2*d + exponent - a - b)
        for u, sums in v.items():
            assert u in good
            e = d - loss[u]
            assert 2 * sum(sums.values()) <= 1 << (2*d + e)
            for z in (1, 2, 5, 26):  # t=1/z. Multiply (1) by 2^(2d) z^(2d).
                assert sum(r * z**(2*d - i) for i, r in sums.items()) <= (
                    ((z*z+1)**e - z**(2*e)) << (2*d))
        if tight and points is hits[0]:
            assert d*2 == n
            assert sum(v[(1 << n) - 1].values()) == 1 << (3*d - 1)
        totals.append(len(v))
    return totals


def run():
    q = 16*677**2
    assert 677*(1000*q)**16 < (1503*(q-1))**16
    assert 1503**5 < 8*1000**5
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        totals = [0, 0]
        count = 0
        for choices in product(range(3), repeat=len(edges)):
            beaten = [0]*n
            for (i, j), c in zip(edges, choices):
                if c == 1:
                    beaten[i] |= 1 << j
                elif c == 2:
                    beaten[j] |= 1 << i
            for i, t in enumerate(verify(beaten)):
                totals[i] += t
            count += 1
        print(f"m={n} partial orientations={count} unions with collisions={totals}")
    for d in range(2, 7):
        extras = [(3 << i, 3 << i) for i in range(4, 2*d, 2)]
        verify([2, 4, 8, 1] + [2, 1]*(d-2), extras, tight=True)
        print(f"d={d} ordered collisions at full union={1 << (d-1)} tight")
    print("PASS  c < 1.503, 1.503^5 < 8, bounds (1) and (2) on tested allocations")


if __name__ == "__main__":
    assert __debug__
    run()
