"""Exact forced-question and interval tests at loss two. Bit zero is the first label."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from omission_rank_two import bits, upsets


def winners(n):
    """Choose one winner in each triple. These give the largest relevant intervals."""
    labels = bits(n)
    triples = list(combinations(labels, 3))
    for choices in product(*triples):
        table = list(zip(map(sum, triples), choices, strict=True))
        h = [0]*(1 << n)
        for x in range(1 << n):
            for t, w in table:
                if t & x == t:
                    h[x] |= w
        yield h


def depth(h):
    """Use any surviving bit. At a leaf check feasibility at the largest input."""
    @cache
    def best(x, yes):
        if yes & ~h[x]:
            return -1
        free = h[x] & ~yes
        d = 0
        while free:
            i = free & -free
            free ^= i
            left = best(x ^ i, yes)
            if left >= d:
                d = max(d, 1 + min(left, best(x, yes | i)))
        return d

    return best


def roots(n, h):
    labels = bits(n)
    full = (1 << n)-1
    best = depth(h)
    bad = [i for i in labels if best(full, i) < n-3]
    assert len(bad) <= 2
    if len(bad) == 2:
        p = sum(bad)
        assert all(not (h[p | j] & p) for j in labels if not j & p)
    assert all(best(full ^ i, 0) >= n-3 for i in labels)
    best.cache_clear()
    return len(bad)


def pack(n, h):
    """Determine disjointness by listing interval points. Maximize by branching."""
    cube = range(1 << n)
    points = [{y for y in cube if h[x] & ~y == 0 and y & ~x == 0} for x in cube]
    adj = [sum(1 << j for j in cube if a.isdisjoint(points[j])) for a in points]

    @cache
    def maximum(mask):
        if not mask:
            return 0
        bit = mask & -mask
        return max(maximum(mask ^ bit), 1 + maximum(mask & adj[bit.bit_length()-1]))

    for fam in upsets(n):
        permitted = sum(1 << x for x in fam if x.bit_count() >= 2)
        assert 4*maximum(permitted) >= len(fam)
    maximum.cache_clear()


def small(n):
    bad = Counter()
    for h in winners(n):
        bad[roots(n, h)] += 1
        if n <= 4:
            pack(n, h)
    assert sum(bad.values()) == {3: 3, 4: 81, 5: 59049}[n]
    print("Labels", n, "maps by number of unavailable roots", sorted(bad.items()))
    if n <= 4:
        print("Upward packing tests", sum(bad.values()) * len(upsets(n)))


def cyclic():
    # A stronger auxiliary statement fails in the common-victim case.
    labels = bits(7)
    beats = {i: labels[(j+2) % 7] | labels[(j+3) % 7] for j, i in enumerate(labels)}
    h = [sum(i for i in labels if x & i and x & beats[i]) for x in range(128)]
    empty = [(a, b) for a, b in combinations(labels, 2) if not h[a | b]]
    assert len(empty) == 7 and all(beats[a] & beats[b] for a, b in empty)
    assert all(not (beats[a] & b and beats[b] & a) for a, b in combinations(labels, 2))
    assert max((x ^ y).bit_count() for x, y in enumerate(h)) == 2
    assert len(set(h)) == 72 and depth(h)(127, 0) == 5
    print("Seven-cycle example, 7 empty pairs, all with common victims, 72 outputs, depth 5.")


def loss_three():
    # First three bits are a_i, last three b_i. Directed cycle on b_i.
    a = bits(3)
    b = bits(6)[3:]
    wins = {}
    for group in combinations(a+b, 4):
        rows = [j for j in range(3) if b[j] in group]
        if len(rows) == 1:
            win = a[rows[0]]
        elif len(rows) == 2:
            win = b[next(j for j in rows if (j+1) % 3 in rows)]
        else:
            win = b[0]
        assert win in group
        wins[sum(group)] = win
    h = []
    for x in range(64):
        y = 0
        for t, i in wins.items():
            if not t & ~x:
                y |= i
        h.append(y)
    best = depth(h)
    bad = [i for i in a+b if best(63, i) < 2]
    assert bad == a and max((x ^ y).bit_count() for x, y in enumerate(h)) == 3
    assert all(any(h[x | i] != i for i in a+b if not x & i)
               for x in range(64) if x.bit_count() == 3)
    assert len(set(h)) == 12 and all(sum(bool(y & i) for y in set(h)) == 4 for i in a+b)
    print("Loss three, unavailable roots", bad, "no dead triple, 12 outputs, 4 per label.")


if __name__ == "__main__":
    for size in range(3, 6):
        small(size)
    cyclic()
    loss_three()
