"""Direct controls for C030. Deterministic. Use Python 3.12 without -O."""
from collections import Counter
from itertools import combinations, product
from math import comb


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def inputs(labels, k):
    for size in range(k):
        for part in combinations(bits(labels), size):
            yield sum(part)


def old(x, triangles):
    # On a triangle add the successor of every chosen vertex.
    y = x
    for i in range(0, 3 * triangles, 3):
        block = (x >> i) & 7
        y |= ((2 * block) % 8 + block // 4) << i
    return y


def check_product(r, extra):
    k = 2 * r + extra
    v = (1 << (3 * r + extra)) - 1
    table = {x: old(x, r) for x in inputs(v, k)}
    values = set(table.values())
    assert len(values) == 5**r * 2**extra - 1 and v not in values
    for x, y in table.items():
        assert x & ~y == 0
        assert all(table[x ^ b] & ~y == 0 for b in bits(x))
        if x.bit_count() > r + extra:
            assert any(table[x ^ b] & b for b in bits(x))
    for i, b in enumerate(bits(v)):
        want = 2 * 5**(r-1) * 2**extra if i < 3*r else 5**r * 2**(extra-1)
        assert sum(not y & b for y in values) == want
    return len(table)


def site(w, holes, p, q):
    a, b = list(bits(w))[:2]
    return w, ((w ^ a, holes | p), (w ^ b, holes | q))


def evaluate(x, v, core, sites, a, t, *, after=False):
    if x.bit_count() <= a:
        return x, "fixed"
    nearby = [s for s in sites if (x & ~s[0]).bit_count() <= t]
    if not nearby:
        return (v ^ core) | old(x & core, 2), "old"
    (w, rows), = nearby
    y = x | w
    test = y if after else x
    hits = 0
    for u, miss in rows:
        if not u & ~test:
            y |= v ^ miss
            hits += 1
    return y, "near" + str(hits)


def exhaustive():
    k, a, t = 6, 2, 1
    v, core = (1 << 21) - 1, 255
    w, z = 31 << 8, 31 << 13
    sites = [site(w, 1, 2, 4), site(z, 8, 16, 32)]
    table, kinds = {}, Counter()
    for x in inputs(v, k):
        y, kind = evaluate(x, v, core, sites, a, t)
        kinds[kind] += 1
        assert x & ~y == 0 and y != v
        if x.bit_count() <= a:
            assert x == y
        pred = [table[x ^ b] for b in bits(x)]
        assert all(p & ~y == 0 for p in pred)
        if x.bit_count() == k-1:
            assert any(table[x ^ b] & b for b in bits(x))
        table[x] = y
    assert len(kinds) == 5
    for (witness, rows), hole in zip(sites, (1, 8)):
        assert table[witness] == v ^ hole
        assert table[rows[0][0]] | table[rows[1][0]] == v ^ hole
    ordinary = {old(x, 2) | (v ^ core) for x in inputs(core, k)}
    values = set(table.values())
    assert len(ordinary) == 99 and ordinary <= values
    print("Two sites, rank 6, 21 labels:", len(table), "inputs,", len(values),
          "values,", len(ordinary), "ordinary,", sorted(kinds.items()))
    # Deliberately broken rules. The trigger must use the original input.
    mixed = (w ^ (1 << 8)) | 1
    assert evaluate(mixed, v, core, sites, a, t)[0] == v ^ 2
    assert evaluate(mixed, v, core, sites, a, t, after=True)[0] == v
    same = [site(w, 1, 2, 2)]
    assert evaluate(w, v, core, same, a, t)[0] == v ^ 3
    third = (z ^ (1 << 13)) | (1 << 8)
    overlap = (3 << 8) | (1 << 14)
    assert overlap.bit_count() > a
    assert all((overlap & ~j).bit_count() == 1 for j in [w, third])
    print("Rejected variants: filled-input test gives full value, equal extra",
          "holes miss target, intersecting sites give ambiguous neighbourhood.")


def every_singleton():
    # Affine lines (x, ax+b, cx+d) over F7. Use only a prefix.
    k, a, t = 8, 3, 1
    core, reserve = 1023, 15 << 10
    v = (1 << (14+343)) - 1
    lines = iter(sum(1 << (14+x+7*((p*x+b) % 7)+49*((q*x+c) % 7))
                     for x in range(7))
                 for p, q, b, c in product(range(7), repeat=4))
    sites = []
    for hole in bits(v):
        w = next(w for w in lines if not w & hole)
        assert not w & (core | reserve | hole) and w.bit_count() == k-1
        assert all((w & z).bit_count() + 2*t <= a for z, _ in sites)
        p, q = list(bits(core & ~hole))[:2]
        sites.append(site(w, hole, p, q))

    def val(x):
        return evaluate(x, v, core, sites, a, t)[0]

    for hole, (w, rows) in zip(bits(v), sites):
        assert val(w) == v ^ hole
        preds = [val(w ^ b) for b in bits(w)]
        assert all(not y & hole for y in preds)
        assert val(rows[0][0]) | val(rows[1][0]) == v ^ hole
        for u, miss in rows:
            assert val(u | hole) == v ^ (miss ^ hole)
    seen = {val(x if x.bit_count() > a else x | reserve)
            for x in inputs(core, k)}
    assert seen == {old(x, 2) | (v ^ core) for x in inputs(core, k)}
    print("Affine lines, rank 8, 357 labels:", len(sites), "forced coatoms,",
          sum(w.bit_count() for w, _ in sites), "predecessors,",
          len(seen), "ordinary values retained. Selected inputs only.")


def six():
    # Two copies of the rank-four example from the search in issue 176.
    spec = ["", "012 013", "023 123", "234 235", "024 034 245 345",
            "045 125 135 145"]
    exceptional = {sum(1 << int(i) for i in word): 1 << j
                   for j, group in enumerate(spec) for word in group.split()}

    def h(x):
        if x.bit_count() >= 5:
            return x
        y = 0
        for team in combinations(bits(x), 3):
            y |= exceptional.get(sum(team), team[0])
        return y

    for copies in (1, 2):
        k = 4 * copies
        v = (1 << (6*copies))-1
        table = {}
        free = Counter()
        for x in inputs(v, k):
            y = 0
            for i in range(0, 6*copies, 6):
                y |= (63 ^ h(63 ^ ((x >> i) & 63))) << i
            assert x & ~y == 0 and y != v
            assert all(table[x ^ b] & ~y == 0 for b in bits(x))
            if all(not table[x ^ b] & b for b in bits(x)):
                free[x.bit_count()] += 1
            table[x] = y
        values = set(table.values())
        assert len(values) == 25**copies-1
        assert max(free) == 3*copies and free[max(free)] == 10**copies
        for b in bits(v):
            assert table[b] == b and v ^ b in values
            assert sum(not y & b for y in values) == 12*25**(copies-1)
            if copies == 2:
                w = next(x for x in table if table[x] == v ^ b and x.bit_count() == k-1)
                assert all(any(table[w ^ j] & i for j in bits(w)) for i in bits(v ^ b))
        print("Rank", k, "rows", len(table), "values", len(values), "omissions per label",
              12*25**(copies-1), "largest free size", max(free))


def identity_extension():
    # A rank-three assignment extended by four independent bits.
    # Give the four old labels a different coatom on each pair of adjacent
    # vertices of a square. Every singleton is fixed.
    base, v, k = 15, 255, 7
    cycle = [1, 2, 4, 8]
    layer = {cycle[j-2] | cycle[j-1]: base ^ cycle[j] for j in range(4)}

    def g(x):
        return base if x.bit_count() >= 3 else layer.get(x, x)

    def f(x):
        return g(x & base) | (x & ~base)

    table = {x: f(x) for x in inputs(v, k)}
    old_values = {g(x) for x in inputs(base, 3)}
    assert len(set(table.values())) == 16*(len(old_values)+1)-1
    for x, y in table.items():
        assert x & ~y == 0 and y != v
        assert all(table[x ^ b] & ~y == 0 for b in bits(x))
    for b in bits(v):
        u = next(x for x in inputs(base, 4) if g(x) == (base & ~b))
        w = u | (v & ~(base | b))
        assert w.bit_count() == k-1 and f(w) == v ^ b
        assert all(any(f(w ^ j) & i for j in bits(w)) for i in bits(v ^ b))
    print("Identity extension:", len(table), "short inputs, all 8 predecessor",
          "unions including four omissions confined to new labels.")


def delete_letters():
    # Six positions with two allowed letters each, two core labels
    # and a reserved letter. Include targets meeting none or all of a word.
    v = (1 << 15)-1
    cases = 0
    seen = set()
    for word in product(*[(1 << i, 2 << i) for i in range(0, 12, 2)]):
        selected = sum(word)
        for target in inputs(v, 4):
            if not target:
                continue
            n = target.bit_count()
            common = selected & target
            rest = selected ^ common
            w = rest ^ sum(list(bits(rest))[:n-common.bit_count()])
            assert w.bit_count() == 6-n and not w & target and not w & ~selected
            seen.add((n, common.bit_count()))
            cases += 1
    assert seen == {(n, j) for n in range(1, 4) for j in range(n+1)}
    print("Word deletions:", cases, "word-target pairs, all", len(seen),
          "size and intersection cases.")


def estimates():
    def ball(m, r):
        return sum(comb(m, j) for j in range(r+1))

    for ell, t in product([1, 2, 3, 7, 13], [1, 2, 5, 8]):
        k, M = 512*ell*t, 2**(2*ell+6)
        m, a, b = M*k, 34*t, M-3

        small, sites, mid = ball(m, a), ball(m, t), ball(m, 16*t)
        assert sites * comb(k, 32*t) < b**(32*t)
        assert sites <= 2**(19*ell*t) and mid <= 2**(240*ell*t)
        assert small <= 2**(476*ell*t)
        assert 2*small + sites**2 <= 2**(480*ell*t)
        left = 2**k-1-2*small-2**(k//2)*mid
        assert left > 2**(k-1)
        assert 16*t*left > m*2**(k-3*ell-11)
        assert 25*2**(k-4)-1+2**(480*ell*t) < 2**(k+1)
    print("Exact binomial and exponent controls: 20 parameter pairs.")
    for t in [4, 5, 12]:
        k = 512*t
        m = k+130560*(t+1)-1
        sites = ball(m, t)
        assert sites*comb(k, 32*t) < 253**(32*t)
        assert 2*ball(m, 34*t) + sites**2 <= 2**(480*t)
    print("Extra pool controls: maximum remainder for t = 4, 5, 12.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print("Triangle products:", sum(check_product(r, j) for r in range(1, 5)
                                    for j in range(3)), "short inputs in 12 products.")
    exhaustive()
    every_singleton()
    identity_extension()
    six()
    delete_letters()
    estimates()
