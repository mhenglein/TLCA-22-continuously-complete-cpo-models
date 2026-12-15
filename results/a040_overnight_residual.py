"""Finite checks for notes/2026-12-15-a040-residual.md (Python 3.11+)."""

from collections import Counter
from functools import cache
from itertools import product


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


@cache
def subsets(v):
    return tuple(x for x in range(v + 1) if not x & ~v)


def valid(f, v):
    return all(not f[x] & ~x and all(not f[x] & ~f[x | i] for i in bits(v ^ x))
               for x in subsets(v))


def loss(f):
    return max((x ^ fx).bit_count() for x, fx in f.items())


def reset(f, d):
    return {x: fx if x.bit_count() > d else 0 for x, fx in f.items()}


@cache
def maps(v):
    # Each survivor chooses an arbitrary increasing predicate on the other bits.
    choices = []
    for i in bits(v):
        u = v ^ i
        options = []
        for values in product((0, i), repeat=1 << u.bit_count()):
            table = dict(zip(subsets(u), values))
            if all(table[x] <= table[x | j] for x in table for j in bits(u ^ x)):
                options.append({x | i: a for x, a in table.items()})
        choices.append(options)
    return tuple({x: sum(row.get(x, 0) for row in rows) for x in subsets(v)}
                 for rows in product(*choices))


def kernels(f, v):
    answer = set()
    for i in bits(v):
        w = [x for x in f if f[x] & i and all(not f[x ^ j] & i for j in bits(x))]
        if len(w) >= 2:
            core = v
            for x in w:
                core &= x
            assert core & i
            answer.add(core)
    return answer


def relabel(table, r):
    # Greatest possible values by iterative propagation back along input edges.
    g = dict.fromkeys(table.values(), r)
    for y, w in table.items():
        g[w] &= y
    while True:
        old = g.copy()
        for y, w in table.items():
            for i in bits(r ^ y):
                g[w] &= old[table[y | i]]
        if old == g:
            return {y: g[w] for y, w in table.items()}


def brute(table, r, delta):
    # Check the existence of a factorization, without any graph calculation.
    for k in maps(r):
        same = {}
        if all(k[y] == same.setdefault(w, k[y]) and
               (k[y] or y.bit_count() != delta + 1) for y, w in table.items()):
            return True
    return False


def inspect(f, v, d, base, r, brute_check=False, require_direct=False):
    t = v ^ base ^ r
    delta = d - base.bit_count()
    s = r.bit_count() - delta
    assert 0 <= delta and s > 0
    disjoint = exact = direct = True
    seen = set()
    counts = Counter()
    for a in subsets(t):
        full = {y: f[base | a | y] for y in subsets(r)}
        table = {y: w for y, w in full.items() if y.bit_count() >= delta + (a == 0)}
        threshold = [y for y in table if y.bit_count() == delta + 1]
        rows = set(table.values())
        assert 0 not in rows
        disjoint &= seen.isdisjoint(rows)
        seen |= rows
        k = relabel(table, r)
        c = {y: sum(i for i in bits(r) if w & ~full[r ^ i]) for y, w in table.items()}
        assert all(not c[y] & ~k[y] for y in table)
        ok = all(k[y] for y in threshold)
        if brute_check:
            assert ok == brute(table, r, delta)
        exact &= ok
        direct &= all(c[y] for y in threshold)
        if ok:
            assert len(rows) >= (1 << s) - (a == 0)
            if a:
                branch = "empty at delta" if 0 in k.values() else "positive at delta"
                counts[branch] += 1
    if require_direct:
        assert disjoint and direct
    if disjoint and exact:
        assert 1 + len(seen) >= 1 << (v.bit_count() - d)
        counts["exact"] += 1
        counts["direct"] += direct
    else:
        counts.clear()
    return counts


def hit_check(f, v, d, base, r):
    t = v ^ base ^ r
    k = v.bit_count() - d
    s = k - t.bit_count()
    markers = []
    for i in bits(t):
        j = f[base | i] & ~f[v ^ i]
        assert j
        markers.append(j & -j)
    assert len(set(markers)) == len(markers)
    image = set(reset(f, d).values())
    assert len(image) >= 1 << k
    if k:
        assert all(sum(bool(w & j) for w in image) >= 1 << (k - 1) for j in markers)
    if s > 0:
        inspect(f, v, d, base, r, require_direct=True)
    else:
        assert len({f[base | a | r] for a in subsets(t)}) == 1 << t.bit_count()


def checks():
    small = Counter()
    for n in range(1, 4):
        v = (1 << n) - 1
        assert len(maps(v)) == (2, 9, 216)[n - 1]
        for f in maps(v):
            assert valid(f, v)
            small["maps"] += 1
            cores = kernels(f, v)
            for d in range(loss(f), n + 1):
                small["map, d"] += 1
                for r in subsets(v):
                    u = v ^ r
                    hit = all(c & r for c in cores)
                    for base in subsets(u):
                        if base.bit_count() > d:
                            continue
                        if d - base.bit_count() < r.bit_count():
                            small["partitions s>0"] += 1
                            small.update(inspect(f, v, d, base, r, brute_check=True))
                        if hit and not f[base] and all(f[base | i] for i in bits(u ^ base)):
                            hit_check(f, v, d, base, r)
                            small["hitting, maximal empty"] += 1
    for key in sorted(small):
        print(f"m=1..3, {key} = {small[key]}")


def examples():
    u, a, b, c = 1, 2, 4, 8
    f = {x: (x & u if x & (a | b) else 0) | (x & a if x & b else 0)
         for x in subsets(7)}
    assert valid(f, 7) and loss(f) == 1
    assert not inspect(f, 7, 1, u, a | b, brute_check=True)
    assert len({f[u | y] for y in (a, b, a | b)}) == 2 and len(set(f.values())) == 4
    print("No common requirement, two nonempty slice values, four values overall")

    f = {x: (x & (b | c)) | (x & u if x & a or (x & 12) == 12 else 0)
         | (x & a if (x & 12) == 12 else 0) for x in subsets(15)}
    assert valid(f, 15) and loss(f) == 1
    passed = inspect(f, 15, 1, u, a | b | c, brute_check=True)
    assert passed["exact"] == 1 and not passed["direct"]
    print("Injective slice on three bits passes reachability alone")

    u, t, w, a, b = 1, 2, 4, 8, 16
    f = {x: (x & (t | w)) | (x & (a | b) if (x & 6) == 6 else 0)
         | (x & u if any((x & i) == i for i in (a | b, t | b, w | a)) else 0)
         for x in subsets(31)}
    assert valid(f, 31) and loss(f) == 2 and u in kernels(f, 31)
    passed = inspect(f, 31, 2, u, a | b, brute_check=True, require_direct=True)
    assert passed["empty at delta"] and passed["positive at delta"]
    print("Conditional requirements pass on all four slices, both counting branches used")


def lift(f, n, delta, extra):
    # Two-element blocks, first half of the bits representatives, last bits identities.
    r = (1 << n) - 1
    base = r << n
    t = ((1 << extra) - 1) << (2 * n)
    v = r | base | t
    d = n + delta
    h = {x: (x & t) | (f[x & (x >> n) & r] << n) for x in subsets(v)}
    assert valid(h, v) and loss(h) <= d
    assert not h[base] and all(h[base | i] for i in bits(t))
    assert all(c & r for c in kernels(h, v))
    hit_check(h, v, d, base, r)
    image = set(reset(h, d).values())
    assert len(image) == len(set(f.values())) << extra
    assert not any(w & r for w in image)
    return image


def blocks():
    count = 0
    for n in range(1, 4):
        for f in maps((1 << n) - 1):
            for delta in range(loss(f), n):
                for extra in (0, 1):
                    lift(reset(f, delta), n, delta, extra)
                    count += 1
    print(f"Two-element block lifts with zero or one extra identity, checks = {count}")
    p = {x: sum(1 << i for i in range(5) if x & (1 << i) and
                any(x & (1 << ((i + j) % 5)) for j in (1, 3))) for x in subsets(31)}
    assert valid(p, 31) and loss(p) == 1 and len(set(p.values())) == 22
    assert all(w & 15 != 6 for w in p.values())
    image = lift(p, 5, 1, 2)
    dim = max(y.bit_count() for y in subsets(4095)
              if len({w & y for w in image}) == 1 << y.bit_count())
    assert len(image) == 88 and dim == 5
    print("Pentagon lift, m=12 d=6 k=6, 88 reset values, largest shattered set size 5")


if __name__ == "__main__":
    assert __debug__, "run with assertions enabled"
    checks()
    examples()
    blocks()
