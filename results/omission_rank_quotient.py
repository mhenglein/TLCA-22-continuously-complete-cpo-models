"""A040. Relabeling by fibres, and a six-label transition obstruction."""
from functools import lru_cache
from itertools import combinations, groupby, product


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def transitions(h):
    v = len(h)-1
    rows = sorted(set(h)-{0})
    upper = {y: {y} for y in rows}
    common = {y: v for y in rows}
    for x, y in enumerate(h):
        if y:
            common[y] &= x
            upper[y].update(h[x+i] for i in bits(v-x))
    for y in reversed(rows):
        for t in sorted(upper[y]-{y}):
            upper[y].update(upper[t])
            common[y] &= common[t]
    atoms = [y for y in rows if all(y not in upper[t] for t in rows if t != y)]
    return rows, upper, common, atoms


def theory(h):
    rows, up, u, atoms = transitions(h)
    both = set()
    for s, t in combinations(rows, 2):
        if all(u[a] & u[s] & u[t] for a in atoms if s in up[a] or t in up[a]):
            both.add((s, t))
    return both


def direct(h):
    # Work on inputs, without the order of rows or its transitive closure.
    rows = sorted(set(h)-{0})
    sets = sorted((x for x, y in enumerate(h) if y), key=int.bit_count)
    pairs = set()
    table = {0: 0}

    def visit(r):
        if r == len(sets):
            pairs.update((a, b) for a, b in combinations(rows, 2) if table[a] == table[b])
            return
        x = sets[r]
        y = h[x]
        needed = 0
        for i in bits(x):
            needed |= table[h[x-i]]
        if y in table:
            if not (needed & ~table[y] or table[y] & ~x):
                visit(r+1)
            return
        z = x
        while z:
            if not needed & ~z:
                table[y] = z
                visit(r+1)
                del table[y]
            z = (z-1) & x
    visit(0)
    return pairs


def controls():
    for m in (2, 3):
        v = (1 << m)-1
        for d in range(m-1):
            domains = [[0] if x.bit_count() <= d else [y for y in range(1, v+1) if not y & ~x]
                       for x in range(v+1)]
            total = count = possible = 0
            for h in product(*domains):
                if any(y & ~h[x+i] for x, y in enumerate(h) for i in bits(v-x)):
                    continue
                hit = theory(h)
                assert hit == direct(h)
                total += 1
                count += len(list(combinations(set(h)-{0}, 2)))
                possible += len(hit)
            print('m', m, 'd', d, 'tables', total, 'pairs', count, 'possible', possible)
    # Vary one winner per pair on four labels.
    total = count = possible = 0
    edges = [e for e in range(16) if e.bit_count() == 2]
    for chosen in product(*(bits(e) for e in edges)):
        h = [0]*16
        for x in range(16):
            for e, t in zip(edges, chosen, strict=True):
                if not e & ~x:
                    h[x] |= t
        assert max((x-y).bit_count() for x, y in enumerate(h)) == 1
        hit = theory(h)
        assert hit == direct(h)
        total += 1
        count += len(list(combinations(set(h)-{0}, 2)))
        possible += len(hit)
    print('m 4 d 1 tournaments', total, 'pairs', count, 'possible', possible)


DEMO = [0,0,0,0,0,0,0,4,0,0,0,8,0,8,4,12,
         0,0,0,1,0,4,16,21,0,16,2,27,8,28,30,31,
         0,0,0,1,0,32,2,39,0,32,32,41,8,41,46,47,
         0,16,2,19,4,52,22,55,8,56,42,59,12,61,62,63]


def six():
    v = 63
    h = DEMO
    assert len(h) == v+1

    def valid(f):
        for x, y in enumerate(f):
            assert not y & ~x and (x-y).bit_count() <= 2
            assert (y == 0) == (x.bit_count() <= 2)
            assert all(not y & ~f[x+i] for i in bits(v-x))
    valid(h)
    rows, up, u, atoms = transitions(h)
    assert atoms == list(bits(v)) and all(h[v-i] == v-i for i in atoms)
    assert all(u[a] == a for a in atoms)
    assert all(y == sum(a for a in atoms if y in up[a]) for y in rows)
    assert not theory(h)
    assert not any(not y & ~u[z] and not z & ~u[y] for y, z in combinations(rows, 2))
    volume = 1 + sum(1 << (u[y]-y).bit_count() for y in rows)
    assert volume <= v+1
    forced = {a: [] for a in atoms}
    greatest = {a: [] for a in atoms}
    for x, y in enumerate(h):
        if not y:
            continue
        before = 0
        for i in bits(x):
            before |= h[x-i]
        assert not any(z != y and not z & ~y and not before & ~z for z in rows)
        if x.bit_count() == 3:
            assert y in atoms
            a = b = x
            for i in bits(v-x):
                a &= h[x+i]
                b &= u[h[x+i]]
            if a == y:
                forced[y].append(x)
            if b == y:
                greatest[y].append(x)
    assert all(forced.values())
    print('six labels, nonempty rows', len(rows), 'volume with empty', volume)
    print('forced triples', forced)
    print('forced at upper endpoints', greatest)
    assert not greatest[1]
    assert [x for x, y in enumerate(h) if y == 1] == [19, 35]
    assert h[35] == 1 and h[43] == h[45] == 41 and 40 not in h
    assert {h[45-i] for i in bits(45)} == {8, 32}
    print('bridge', [(x, h[x]) for x in (35,43,45)], 'facets', [h[45-i] for i in bits(45)])
    new = h.copy()
    new[19] = 16
    valid(new)
    assert set(new) == set(h)
    merged = theory(new)
    assert merged
    print('after rerouting 19', sorted(merged))
    print('image size with empty', len(set(h)), 'target', 16)


def parts(group):
    if not group:
        yield ()
        return
    for rest in parts(group[1:]):
        yield ((group[0],),) + rest
        for j, cls in enumerate(rest):
            yield rest[:j] + ((group[0],) + cls,) + rest[j+1:]


def closure_at(x, upper, jumps):
    seen = set()
    queue = [x]
    while queue:
        v = queue.pop()
        if v not in seen:
            seen.add(v)
            queue.extend(upper[v])
            queue.extend(jumps.get(v, ()))
    return seen


def make_graph(data):
    src = [x for x, c in data.items() if not c]
    upper = {x: [y for y in data if x != y and not x & ~y] for x in data}
    groups = {a: tuple(g) for a, g in groupby(sorted(data, key=data.get), key=data.get)}
    return src, upper, groups


def partition_min(data, j):
    src, upper, groups = make_graph(data)
    best = None
    for split in product(*(parts(g) for g in groups.values())):
        size = sum(map(len, split))
        if best is not None and best <= size:
            continue
        jumps = {x: cls for partition in split for cls in partition for x in cls}
        for x in src:
            a = j
            for y in closure_at(x, upper, jumps):
                a &= y
            if not a:
                break
        else:
            best = size
    return best


def cut_min(data, j):
    src, upper, groups = make_graph(data)
    nonempty = [a for a in groups if a]
    for s in range(len(nonempty)+1):
        for cut in combinations(nonempty, s):
            jumps = {x: groups[c] for x, c in data.items() if c and c not in cut}
            if all(y & j for x in src for y in closure_at(x, upper, jumps)):
                return len(groups)+s
    return None


def direct_min(data, j):
    order = sorted(data, key=int.bit_count)
    choices = {x: [data[x] | a for a in range(j+1) if not a & ~(x & j) and data[x] | a]
               for x in order}
    best = None
    table = {}

    def visit(pos):
        nonlocal best
        count = len(set(table.values()))
        if best is not None and count >= best:
            return
        if pos == len(order):
            best = count
            return
        x = order[pos]
        for z in choices[x]:
            if all(y & ~x or not a & ~z for y, a in table.items()):
                table[x] = z
                visit(pos+1)
                del table[x]
    visit(0)
    return best


@lru_cache(None)
def trace_check(items, j):
    data = dict(items)
    value = direct_min(data, j)
    assert value == partition_min(data, j)
    if j.bit_count() == 1:
        assert value == cut_min(data, j)
    return value


def compression_check():
    for d in (1, 2):
        layers = [x for x in range(16) if x.bit_count() == d+1]
        tests = feasible = cuts = positive = 0
        for wins in product(*(bits(t) for t in layers)):
            h = [0]*16
            for x in range(16):
                for t, a in zip(layers, wins, strict=True):
                    if not t & ~x:
                        h[x] |= a
            for i in bits(15):
                for j in range(16):
                    if j & i:
                        continue
                    tests += 1
                    c = {x: h[x+i] & ~(i | j) for x in range(16)
                         if not x & i and x.bit_count() >= d}
                    opt = trace_check(tuple(c.items()), j)
                    ok = all(y != i or t & j for t, y in zip(layers, wins, strict=True))
                    assert (opt is not None) == ok
                    feasible += int(ok)
                    if j.bit_count() == 1:
                        cuts += 1
                        positive += int(ok and opt > len(set(c.values())))
        print('compression m 4 d', d, 'instances', tests, 'feasible', feasible,
              'one replacement', cuts, 'positive finite cuts', positive)


def demo_check(h):
    new = list(h)
    new[19] = 16
    new[35] = 32
    new[51] = 50
    assert len(set(new)) == 26
    assert all(not y & ~x and (x-y).bit_count() <= 2 for x, y in enumerate(new))
    assert all(not a & ~b for x, a in enumerate(new) for y, b in enumerate(new) if not x & ~y)
    c = {x: h[x+1] & ~3 for x in range(64) if not x & 1 and x.bit_count() >= 2}
    opt = direct_min(c, 2)
    assert opt == cut_min(c, 2)
    print('six-label rerouting removes one row, compression at i=1 j=2',
          'traces', len(set(c.values())), 'minimum split blocks', opt-len(set(c.values())),
          'optimal proper count', opt)


if __name__ == '__main__':
    assert __debug__
    controls()
    six()
    compression_check()
    demo_check(DEMO)
