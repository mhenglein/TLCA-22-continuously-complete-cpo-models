"""C017. Check the integer estimate and two distinctions in the Lean proof."""
from itertools import combinations

from endpoint_control import subsets


def inequalities():
    # The least Z for fixed m, s minimizes P, then N.
    for m in range(8, 17):
        totals = []
        for s in range(m+1):
            z = next(i for i in range(15*m+1) if i*(m-6) >= 5*m and
                     (m == 8 or 2*(m-6)*i + 5*s >= 15*m))
            p = next(i for i in range(15*m+z+1) if (m-3)*i >= 15*m+z)
            n = next(i for i in range(24*m+s+z+p+1) if (m-2)*i >= 24*m+s+z+p)
            totals.append(2*m+1+n)
        print("labels", m, "minimum from integer bounds", min(totals))
        assert min(totals) >= (63 if m == 16 else 57)
    # A numerical tuple satisfying even the fractional constraints.
    m, s, z, p, n = 10, 0, 20, 25, 36
    assert 5*m <= (m-6)*z and 15*m <= 2*(m-6)*z+5*s
    assert z >= 10*m/(m-5)
    assert 15*m+z <= (m-3)*p and 24*m+s+z+p <= (m-2)*n
    assert 2*m+1+n == 57


def table(m, block, generators):
    # A pair can add a block of labels and a tag to the value. The order
    # compares both components. The atoms see only the labels.
    v = frozenset(range(m))
    empty = frozenset()
    inputs = subsets(v, 6)
    tags = frozenset(generators.values())
    f = {}
    for u in inputs:
        active = frozenset(x for pair, x in generators.items() if pair <= u)
        f[u] = (u | block if active else u, active)
    entries = set(f.values()) | {(v-{i}, tags) for i in v}

    def below(a, b):
        return a[0] <= b[0] and a[1] <= b[1]

    assert all(f[frozenset({i})] == ({i}, empty) for i in v)
    assert all(a < v for a, _ in entries)
    assert all(below(f[t], f[u]) for u in inputs for t in subsets(u, 6))
    assert all((v-{i}, tags) in entries for i in v)
    assert all(a == {i for i in v if below(f[frozenset({i})], (a, b))}
               for a, b in entries)
    pairs = [u for u in inputs if len(u) == 2]
    used = {w: set().union(*(u for u in pairs if f[u] == w))
            for w in {f[u] for u in pairs}}
    marked = set().union(*(e for (b, _), e in used.items() if len(b) == m-4))
    assert all(len(e) <= m-6 for (b, _), e in used.items() if len(b) == m-4)
    for i in v:
        assert sum(i in e for e in used.values()) >= 5
    z = sum(m-3-len(b) for b, _ in used)
    p = len({w for u, w in f.items() if 2 <= len(u) <= 3})
    n = len({w for u, w in f.items() if 2 <= len(u) <= 4})
    assert (m-3)*p >= 15*m+z
    assert (m-2)*n >= 24*m+len(marked)+z+p
    assert len(entries) >= 2*m+1+n
    print("table", m, "entries", len(entries), "supports", len({b for b, _ in entries}),
          "marked", len(marked), "Z P N", z, p, n)
    if m == 8:
        # A nonmaximal value has three unmarked endpoints and costs two.
        # The per-value inequality with coefficient 2(m-6) would give 9 <= 8.
        assert not marked
        w = (block, tags)
        charge = 3*len(used[w])
        limit = 2*(m-6)*(m-3-len(block))
        assert (charge, limit) == (9, 8)
        print("eight-label local charge", charge, "exceeds", limit)
        return

    assert marked == {0, 1, 2}
    a, b = (block, frozenset({'a'})), (block, frozenset({'b'}))
    assert a != b and not below(a, b) and not below(b, a)
    assert used[a] == {0, 1} and used[b] == {0, 2}
    for w, endpoints in used.items():
        cost = m-3-len(w[0])
        assert sum(2 if i in marked else 3 for i in endpoints) <= 2*(m-6)*cost
    assert 2*(m-6)*z+5*len(marked) >= 15*m
    for i in marked:
        j = 1 if i == 0 else 0
        local = (v-block) | {j}
        atoms = {a: f[frozenset({i, a})] for a in local}
        assert len(local) == 5
        assert all(not all(below(w, x) for w in atoms.values()) for x in entries)
        for t in subsets(local, 5):
            assert {a for a in local if below(atoms[a], f[t | {i}])} == t
        assert len({f[t | {i}] for t in subsets(local, 4) if t}) == 25
    print("two incomparable values with one support, all three restrictions give 25")


if __name__ == "__main__":
    inequalities()
    three = frozenset(range(3))
    table(8, three, {frozenset(u): 'a' for u in combinations(three, 2)})
    table(9, frozenset(range(5)), {frozenset({0, 1}): 'a', frozenset({0, 2}): 'b'})
