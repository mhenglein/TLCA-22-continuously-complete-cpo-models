"""Python 3.12, no -O. Exhaustive, no seed, solver or search cap."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("assertions required")

# A038, Z bits 0 and 1, K bits 2 through 4. Index = input mask.
TABLE = (
    0, 0, 0, 0,  0, 0, 0, 3,
    0, 0, 0, 3,  0, 1, 2, 3,
    0, 0, 0, 3,  0, 1, 2, 3,
    0, 1, 2, 3, 28,29,30,31,
)


def verify(table):
    # Independent set predicates, including the extensive dual.
    v = frozenset(range(5))
    z = frozenset({0, 1})
    sets = [frozenset(i for i in v if a >> i & 1) for a in range(32)]
    assert len(table) == 32 and all(0 <= b < 32 for b in table)
    h = {a: sets[b] for a, b in zip(sets, table)}
    assert len(h) == 32
    for a, b in h.items():
        assert b <= a and len(a - b) <= 2
        assert bool(b) == (len(a) > 2)
        if z <= a:
            assert b == (v if a == v else z if a != z else frozenset())
        for t in h:
            if a <= t:
                assert b <= h[t]
    c = {s: v - h[v - s] for s in sets if len(s) < 3}
    assert len(c) == 16
    assert all(s <= c[s] < v for s in c)
    assert all(c[s] <= c[t] for s in c for t in c if s <= t)
    outputs = set(c.values())
    assert len(set(h.values())) == 8 and len(outputs) == 7
    return tuple(sum(i not in y for y in outputs) for i in range(5))


def enumerate_maps(n, fixed):
    # Rank 3. Subsets precede strict supersets. Check all covers.
    h = [0] * (1 << n)
    bits = [1 << i for i in range(n)]
    for a in range(len(h)):
        if a.bit_count() <= n - 3:
            assert fixed.get(a, 0) == 0
            fixed[a] = 0

    def visit(a):
        if a == len(h):
            yield tuple(h)
            return
        lower = 0
        for i in bits:
            if a & i:
                lower |= h[a ^ i]
        upper = a
        for t, y in fixed.items():
            if a & t == a:
                upper &= y
        for b in ([fixed[a]] if a in fixed else range(1 << n)):
            if b & lower == lower and b & upper == b and (a ^ b).bit_count() <= n - 3:
                h[a] = b
                yield from visit(a + 1)

    yield from visit(0)


def dual(n):
    # Enumerate C directly. Empty input is fixed to empty. Choose singletons
    # first, then every proper value containing both singleton values.
    v = frozenset(range(n))
    block = v - set(range(2 if n == 5 else 3))
    proper = [frozenset(s) for r in range(n) for s in combinations(v, r)]
    singles = [s for s in proper if len(s) == 1]
    pairs = [s for s in proper if len(s) == 2]

    def choices(s):
        return [block] if s <= block else [t for t in proper if s <= t]

    hist, profiles = {}, set()
    for ys in product(*map(choices, singles)):
        c = dict(zip(singles, ys))
        domains = [[t for t in choices(p) if all(c[s] <= t for s in singles if s <= p)]
                   for p in pairs]
        for zs in product(*domains):
            out = set(ys + zs + (frozenset(),))
            size = len(out) + 1
            hist[size] = hist.get(size, 0) + 1
            profiles.add(tuple(sum(i not in t for t in out) for i in range(n)))
    return hist, profiles


def two_loss():
    h = (0,0,0,0,0,0,0,1,0,0,0,1,0,1,2,3,
         0,0,0,1,0,1,2,3,0,8,16,25,16,25,18,31)
    for a, y in enumerate(h):
        assert y & a == y and (a ^ y).bit_count() <= 2
        assert bool(y) == (a.bit_count() > 2)
        assert all(y & z == y for b, z in enumerate(h) if a & b == a)
        if a.bit_count() == 4:
            assert y != a
    assert h[25] == 8 and h[31] == 31
    assert {y for y in h if y & 8} == {8, 25, 31}
    print("two-loss triple winner 8 occurs in 3 of", len(set(h)))


def main():
    two_loss()
    print("table omissions", verify(TABLE))
    fixed = {a: 3 for a in range(7, 31, 4)}
    fixed[31] = 31
    maps = list(enumerate_maps(5, fixed))
    assert TABLE in maps and len(maps) == 61
    profiles = {verify(h) for h in maps}
    assert profiles == {(4, 4) + p for p in product(range(1, 5), repeat=3) if 4 in p}
    assert dual(5) == ({8: 61}, profiles)
    print("d=2 completions, profiles", len(maps), len(profiles))

    # d=3 compressed to four bits, Z=7, extra bit=8.
    sizes, compressed = [], set()
    for g in enumerate_maps(4, {7: 7, 15: 15}):
        image = set(g)
        sizes.append(len(image))
        counts = {i: sum(bool(y & i) for y in image) for i in (1, 2, 4, 8)}
        compressed.add(tuple(counts.values()))
        assert sorted(counts[i] for i in (1, 2, 4))[1] >= 4
        for i, j in combinations(counts, 2):
            for w in (i, j):
                if g[i | j] & w:
                    assert counts[w] >= 4
    assert (len(sizes), min(sizes), sizes.count(8)) == (1811, 8, 45)
    assert dual(4) == ({s: sizes.count(s) for s in set(sizes)}, compressed)
    print("d=3 compressed maps, minimum, minimizers", len(sizes), min(sizes), sizes.count(8))


if __name__ == "__main__":
    main()
