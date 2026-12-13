"""Independent finite checks for the eleven points of C012. Python 3.11+."""
from itertools import combinations, permutations, product

LABELS = frozenset("abcd")
EMPTY = frozenset()
POINTS = tuple(frozenset(t) for i in range(3) for t in combinations(sorted(LABELS), i))
FACES = tuple(frozenset(t) for t in ("abc", "abd", "acd", "bcd"))
ORDERS = tuple(permutations(sorted(LABELS), 3))
TRIPLES = tuple(product(POINTS, repeat=3))


def allowed(t, j, cumulative=True):
    labels = frozenset().union(*t)
    return len(labels) < 3 or (
        all(len(x) == 1 for x in t)
        and labels in (FACES[: j + 1] if cumulative else FACES[j : j + 1])
    )


def atomic(mask):
    return tuple(frozenset(c for i, c in enumerate(sorted(LABELS))
                           if mask & (1 << (4 * k + i))) for k in range(3))


def minimal_failures(j):
    # Any family of triples is bounded in test j exactly when the union
    # of its label occurrences is allowed. Test all 12-bit occurrence sets.
    failing = {m for m in range(1 << 12) if not allowed(atomic(m), j)}
    minimal = {m for m in failing if all(
        m ^ (1 << i) not in failing for i in range(12) if m & (1 << i))}
    assert {m.bit_count() for m in minimal} == {3}
    return len(minimal)


def extension(s, t):
    d = dict(zip(s, t, strict=True))
    return {x: frozenset(d[l] for l in x if l in d) for x in POINTS}


def signature(s, cumulative=True):
    t = tuple(frozenset([l]) for l in s)
    return frozenset(j for j in range(3) if allowed(t, j, cumulative))


def transitions(cumulative):
    # The graph is invariant even if an automorphism ignores the test names.
    return {(s, t) for s in ORDERS for t in ORDERS
            if signature(s, cumulative) <= signature(t, cumulative)}


def autos(edges):
    result = []
    for p in permutations(sorted(LABELS)):
        d = dict(zip(sorted(LABELS), p, strict=True))
        action = {s: tuple(d[x] for x in s) for s in ORDERS}
        if all((action[s], action[t]) in edges for s, t in edges):
            result.append("".join(p))
    return result


def main():
    assert len(POINTS) == 11
    legal = [[q for q in TRIPLES if allowed(q, j)] for j in range(3)]
    print("points", len(POINTS), "ordered triples", len(TRIPLES))
    print("allowed", [len(a) for a in legal])
    print("minimal failing occurrence sets", [minimal_failures(j) for j in range(3)])
    print("every minimal failure uses three occurrences")
    edges = transitions(True)
    for s, t in product(ORDERS, repeat=2):
        f = extension(s, t)
        assert all(f[x] <= f[y] for x, y in product(POINTS, repeat=2) if x <= y)
        keeps = all(allowed((f[a], f[b], f[c]), j)
                    for j, ts in enumerate(legal) for a, b, c in ts)
        assert keeps == ((s, t) in edges)
    assert autos(edges) == ["abcd"]
    print("ordered transitions", len(edges), "of", len(ORDERS)**2, "symmetries", autos(edges))
    flat = autos(transitions(False))
    assert len(flat) == 6
    print("noncumulative control", len(flat), "symmetries", flat)
    bad, good = extension("abc", "bcd"), extension("bcd", "bcd")
    assert bad[EMPTY] == good[EMPTY] == EMPTY
    assert set(bad.values()) == set(good.values())
    assert len(set(bad.values())) == 7 and all(good[x] <= x for x in POINTS)
    for f in bad, good:
        fails = [sum(not allowed((f[x], f[y], f[z]), j) for x, y, z in ts)
                 for j, ts in enumerate(legal)]
        assert fails == ([6, 6, 6] if f == bad else [0, 0, 0])
        print("bad" if f == bad else "good", "range", len(set(f.values())), "violations", fails)
    print("PASS finite data only")


if __name__ == "__main__":
    main()
