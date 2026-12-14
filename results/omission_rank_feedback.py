"""Exact controls for the position test. Python 3.11+, assertions enabled."""
from itertools import combinations, permutations, product


def separate(g, positions, pool):
    """Find leaves (chosen positions, input) of a tree, or return None."""
    if not pool:
        return None
    if not positions:
        return [(0, pool[0])]
    for i in positions:
        rest = [j for j in positions if j != i]
        for a in (0, i):
            left = separate(g, rest, [u for u in pool if g[u] & i == a])
            if left is None:
                continue
            right = separate(g, rest, [u for u in pool if u & i == a])
            if right is not None:
                return left + [(s+i, u) for s, u in right]
    return None


def disjoint(g, pair, other):
    s, u = pair
    t, v = other
    return bool((s & ~t & ~(u ^ g[v])) | (t & ~s & ~(v ^ g[u])))


def check_leaves(g, leaves):
    assert len(leaves) == len({s for s, _ in leaves})
    assert all(disjoint(g, a, b) for a, b in combinations(leaves, 2))


def test_binary():
    survived = failed = 0
    bad = set()
    for g in product(*([x ^ d for d in (3, 5, 6, 7)] for x in range(8))):
        # The two elementary tree tests leave only these cases.
        if any({g[x] & i for x in range(8)
                if not x & i and (g[x] ^ g[x+i]) & i == 0} != {0, i}
               for i in (1, 2, 4)):
            continue
        survived += 1
        tree = separate(g, [1, 2, 4], list(range(8)))
        if tree is None:
            failed += 1
            bad.add(g)
        else:
            assert sorted(s for s, _ in tree) == list(range(8))
            check_leaves(g, tree)
    g = tuple(7 if x.bit_count() <= 1 else 0 for x in range(8))
    assert bad == {tuple(g[x ^ z] ^ z for x in range(8)) for z in range(8)}
    print('binary triples', 8**8, 'after distance test', 4**8,
          'after line test', survived, 'exceptional', failed)
    return g


def marks(s, u):
    return sum(1 << (i if u >> i & 1 else i+3)
               for i in range(3) if s >> i & 1)


def test_cover(g):
    rows = [0] + [9*(1 << j) | marks(7, w) for j in range(3) for w in (0, 7)]
    assert len(set(rows)) == 7
    for s, u in product(range(8), repeat=2):
        assert any(not marks(s, u) & ~r and not marks(7-s, g[u]) & r
                   for r in rows)
    # A direct certificate of the matching lower bound without monotonicity.
    leaves = []
    for s, b in [(0, 7), (2, 5), (4, 0), (3, 6), (5, 3), (6, 2), (7, 1)]:
        u = next(v for v in range(8) if (v & s | (7-g[v]) & (7-s)) == b)
        leaves.append((s, u))
    check_leaves(g, leaves)
    print('relaxed binary obstruction', len(rows), 'boxes', len(leaves),
          'pairwise incompatible demands')


# Ten times the payment. The low three bits are the three labels of
# value one. In the base orientation, u=1 and g[u]=7.
TENTHS = {0: 10, 1: 20, 9: 12, 16: 20, 17: 30, 18: 9, 19: 16, 24: 20,
          25: 30, 26: 14, 27: 15, 48: 20, 49: 60, 51: 30, 56: 20, 57: 60,
          59: 30, 63: 10}


def reorder(mask, p, flip):
    return sum(1 << (p[i % 3] + 3*((i // 3) ^ flip))
               for i in range(6) if mask >> i & 1)


def price(mask):
    return TENTHS.get(min(mask, reorder(mask, (0, 2, 1), 0)), 0)


def test_prices():
    for mask in range(64):
        assert sum(price(reorder(mask, p, flip)) for p in permutations(range(3))
                   for flip in (0, 1)) == 120
    # Enumerate the rows directly, extending lower neighbors. This check
    # does not enumerate single-bit functions or prune by image inclusion.
    rows = [None]*8
    options = [[p for p in range(64)
                if not marks(s, 1) & ~p and not marks(7-s, 7) & p]
               for s in range(8)]

    def extend(s):
        if s == 8:
            yield sum(price(p) for p in set(rows))
            return
        for p in options[s]:
            if all(not s & i or not rows[s-i] & ~p for i in (1, 2, 4)):
                rows[s] = p
                yield from extend(s+1)

    values = list(extend(0))
    assert len(values) == 25920 and min(values) == 80
    print('prices on 64 rows, sum per row 6, monotone tables', len(values),
          'minimum in tenths', min(values), 'tight', values.count(80))


def actual(n, alph, f, q):
    """Check the full assignment with the prescribed last layer."""
    v = set(range(n*alph))
    h = {}
    for t in range(n):
        for a in combinations(range(n*alph), t):
            s = frozenset(a)
            known = {i // alph: i % alph for i in s}
            if t == n-1 and len(known) == n-1:
                i, = set(range(n)) - known.keys()
                x = tuple(known.get(j, 0) for j in range(n))
                y = f(x)[i]
                assert all(f(x[:i]+(b,)+x[i+1:])[i] == y for b in range(alph))
                h[s] = frozenset([i*alph + y])
            else:
                h[s] = frozenset(v - s)
            assert h[s] and not h[s] & s
            assert all(h[s] <= h[s-{i}] for i in s)
    image = set(h.values())
    c = max(sum(i in r for r in image) for i in v)
    assert len(image) >= 2**n-1 and c >= 2**(n-1)
    for u in product(range(alph), repeat=n-1):
        z = f(u+(0,))[-1]
        assert f(u+(z,))[:-1] == q(u)
    print('actual assignment', n, 'positions of size', alph, 'proper',
          len(image), 'largest omission count', c)


if __name__ == '__main__':
    anti = test_binary()
    test_cover(anti)
    test_prices()
    actual(4, 2, lambda x: (x[3],)*3 + (int(sum(x[:3]) <= 1),),
           lambda u: (int(sum(u) <= 1),)*3)
    for p in range(2, 7):
        z = lambda u: min(set(range(p+1))-set(u[:p]))
        for u in product(range(p+1), repeat=p):
            assert z(u) not in u
        if p == 2:
            actual(3, 3, lambda x: (x[2], x[2], z(x)), lambda u: (z(u),)*2)
    print('missing-symbol obstruction for 2 through 6 positions')
