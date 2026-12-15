"""Exact finite checks of the test for varying unused positions."""
from functools import cache
from itertools import permutations, product
from random import Random


def properties(q, table):
    n = len(q)
    full = tuple(range(n))
    arcs = set()
    protected = {(j, i): set(range(q[j])) for j in full for i in full if i != j}
    for x, y in table.items():
        for i in full:
            line = [table[x[:i]+(v,)+x[i+1:]] for v in range(q[i])]
            for j in full:
                seen = {t[j] for t in line}
                if len(seen) > 1:
                    assert i != j
                    arcs.add((i, j))
                if i != j:
                    protected[j, i].intersection_update(seen)
    return arcs, protected


def ordered(q, arcs, protected):
    for perm in permutations(range(len(q))):
        ok = True
        for k, j in enumerate(perm):
            z = set(range(q[j]))
            for i in perm[:k]:
                if (j, i) in arcs:
                    z.intersection_update(protected[j, i])
            if not z:
                ok = False
                break
        if ok:
            return perm
    return None


def admits_tree(q, table, first=None):
    """Direct predicate. No graph, fixed evaluation order or elimination."""
    n = len(q)
    indices = tuple(range(n))
    # On a partial input the absent requirements may use separate completions.
    groups = {}
    for x, y in table.items():
        for flags in product((0, 1), repeat=n):
            u = tuple(x[i] if flags[i] else None for i in indices)
            if u not in groups:
                groups[u] = [set() for _ in indices]
            for i in indices:
                if u[i] is None:
                    groups[u][i].add(y[i])
    items = list(groups.items())

    @cache
    def search(rest, available):
        if not available:
            return False
        if not rest:
            return True
        for i in rest:
            after = tuple(j for j in rest if j != i)
            for x in range(q[i]):
                if rest == indices and first is not None and (i, x) != first:
                    continue
                pos = tuple(t for t in available if items[t][0][i] == x)
                neg = tuple(t for t in available if x in items[t][1][i])
                if search(after, pos) and search(after, neg):
                    return True
        return False
    return search(indices, tuple(range(len(items))))


def check_small():
    q = (2,)*3
    total = ordered_count = cyclic = extra = 0
    for tables in product(range(16), repeat=3):
        f = {}
        for x in product(range(2), repeat=3):
            row = []
            for i in range(3):
                a, b = x[:i]+x[i+1:]
                row.append(tables[i] >> (2*a+b) & 1)
            f[x] = tuple(row)
        arcs, protected = properties(q, f)
        total += 1
        order = ordered(q, arcs, protected)
        if order is None:
            continue
        ordered_count += 1
        if ordered(q, arcs, {e: set() for e in protected}) is None:
            cyclic += 1
        if ordered(q, arcs, {e: s if len(s) == 2 else set()
                             for e, s in protected.items()}) is None:
            extra += 1
        i = order[0]
        a = next(iter(y[i] for y in f.values()))
        for x, y in f.items():
            if all(x[j] in protected[j, i] for j, t in arcs if t == i):
                a = y[i]
                break
        else:
            raise AssertionError('no first question')
        assert admits_tree(q, f, (i, a))
    print('binary triples', total, 'pass order', ordered_count,
          'of which cyclic', cyclic, 'need partial ranges', extra)


def check_blocks():
    rng = Random(1742257)
    q = (3,)*4
    n = 0
    second = 0
    for _ in range(12):
        f0 = [rng.randrange(3) for _ in range(3)]
        f1 = [rng.randrange(3) for _ in range(3)]
        f2 = [[rng.randrange(3) for _ in range(3)] for _ in range(3)]
        f3 = [[rng.randrange(3) for _ in range(3)] for _ in range(3)]
        # Two blocks {0,1} then {2,3}. Reverse dependencies use both
        # endpoints. On varying 0 or 1 the supplier need only offer zero.
        f = {(a, b, c, d): ((f0[b]+c+d) % 3, (f1[a]+c) % 3,
                            0 if not a or not b else f2[b][d],
                            0 if not a else f3[b][c])
             for a, b, c, d in product(range(3), repeat=4)}
        arcs, protected = properties(q, f)
        assert all(0 in protected[j, i] for j, i in arcs if i < 2 <= j)
        # Extra sample test only. An arbitrary first value is not guaranteed.
        assert admits_tree(q, f, (0, f[0, 0, 0, 0][0]))
        n += 1
        # The root from evaluating the second position at first input zero.
        assert admits_tree(q, f, (0, f[0, f1[0], 0, 0][0]))
        second += 1
    print('two ternary blocks, direct trees', n)
    print('two ternary blocks, roots from the proof', second)
    pair = {(a, b): (b, 1) for a, b in product(range(2), repeat=2)}
    assert not admits_tree((2, 2), pair, (0, 0))
    assert admits_tree((2, 2), pair, (0, 1))
    print('specified first value can fail')


if __name__ == '__main__':
    check_small()
    check_blocks()
