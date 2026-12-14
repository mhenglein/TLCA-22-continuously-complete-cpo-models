"""Matching obstruction and actual omission checks for the A040 pair note."""
from itertools import combinations
from math import comb


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def masks(n, size):
    return [sum(1 << j for j in js) for js in combinations(range(n), size)]


def exclude(s):
    """Exhaust all propagated domains after two symmetry choices."""
    n = 2 * s
    full = (1 << n) - 1
    vertices = masks(n, s)
    index = {v: j for j, v in enumerate(vertices)}
    adjacent = [[index[v ^ a ^ b] for a in bits(v) for b in bits(v ^ full)]
                for v in vertices]
    opposite = {1 << i: 1 << (i ^ 1) for i in range(n)}
    nodes = 0

    def feasible(dom, todo):
        nonlocal nodes
        nodes += 1
        while todo:
            k = todo.pop()
            forbidden = opposite[dom[k]]
            for j in adjacent[k]:
                if dom[j] & forbidden:
                    dom[j] ^= forbidden
                    if not dom[j]:
                        return False
                    if dom[j].bit_count() == 1:
                        todo.append(j)
        p = min((i for i, v in enumerate(dom) if v.bit_count() > 1),
                key=lambda i: dom[i].bit_count(), default=None)
        if p is None:
            return True
        for b in bits(dom[p]):
            trial = dom.copy()
            trial[p] = b
            if feasible(trial, [p]):
                return True
        return False

    anchor = sum(1 << (2 * i) for i in range(s))
    a, b = index[anchor], index[anchor ^ 3]
    start = vertices.copy()
    start[a], start[b] = 1, 4
    assert not feasible(start, [a, b])
    print(f"s={s}  avoiding rules=0  nodes={nodes}")


def construction(s):
    p = (1 << s) - 1
    q = p << s
    full = p | q
    n = 2 * s

    def choose(t):
        part = t & p
        if not part or part.bit_count() >= 3:
            return t & -t
        i = (part & -part).bit_length() - 1
        if part.bit_count() == 1:
            for a in (1, 2):
                y = 1 << (s + (i + a) % s)
                if y & t:
                    return y
            raise AssertionError("missing successor")
        j = part.bit_length() - 1
        return 1 << (j if (i - j) % s in (1, 2) else i)

    winners = {t: choose(t) for t in masks(n, s)}
    assert all(w.bit_count() == 1 and w & t for t, w in winners.items())
    graph = [set() for _ in range(n)]
    for x in masks(n, s + 1):
        w = {winners[x ^ b].bit_length() - 1 for b in bits(x)}
        assert not any(i + s in w for i in w)
        for i in w:
            graph[i].update(w - {i})
    assert len(graph[s]) >= s
    print(f"s={s}  winners={len(winners)}  extensions={comb(n, s+1)}"
          f"  avoided mates={s}  degree(0')={len(graph[s])}")
    if s > 7:
        return

    h = [winners.get(x, 0) for x in range(full + 1)]
    for x in range(full + 1):
        for b in bits(x):
            h[x] |= h[x ^ b]
        assert not h[x] & ~x and (x ^ h[x]).bit_count() < s

    def previous(r):
        return (r >> 1) | ((r & 1) << (s - 1))

    images = set(h)
    assert h[full] & q == q
    witnesses = {h[full]}
    for r in range(p):
        base = previous(r)
        for missing in bits(p ^ r):
            x = base | (q ^ (missing << s))
            assert h[x] >> s == r and h[x] & p & ~base == 0
        witnesses.add(h[x])
        for j in bits((p ^ r) & base):
            x = base | previous(j) | (q ^ (j << s))
            assert h[x] >> s == r and h[x] & p & ~base == previous(j)
            witnesses.add(h[x])
    assert len(witnesses) == (1 << s) + s * (1 << (s - 2))
    assert witnesses <= images
    def incidences(family):
        return [sum(bool(y & b) for y in family) for b in bits(q)]
    assert set(incidences(witnesses)) == {(1 << (s - 1)) + s * (1 << (s - 3))}
    print(f"     witnesses={len(witnesses)}  outputs={len(images)}"
          f"  minimum Q occurrences={min(incidences(images))}")


if __name__ == "__main__":
    for arity in range(2, 5):
        exclude(arity)
    for arity in range(5, 10):
        construction(arity)
