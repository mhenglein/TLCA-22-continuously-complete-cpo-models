"""Direct controls for the tag construction. Run with Python 3.11 or later."""
from itertools import combinations, product
from functools import cache


def subsets(base, r):
    return (frozenset(s) for i in range(r + 1) for s in combinations(base, i))


def labels(n, r):
    return [(a, A) for a in range(n) for A in subsets(range(n), r) if a not in A]


def survives(x, missing):
    a, A = x
    return all(b in A and a not in B for b, B in missing)


def rank_two():
    V = labels(3, 1)
    m = len(V)
    top = (1 << m) - 1
    rows = range(1 << m)
    H = []
    for X in rows:
        missing = [y for j, y in enumerate(V) if not (X >> j) & 1]
        H.append(sum(1 << i for i, x in enumerate(V) if survives(x, missing)))
    assert all(not y & ~x for x, y in enumerate(H))
    assert max((x ^ y).bit_count() for x, y in enumerate(H)) == m - 2
    assert all(not H[x] & ~H[x | (1 << i)] for i in range(m) for x in rows)
    # Compute actual intervals as sets of points. Then intersect them directly.
    I = [{y for y in rows if not y & ~x and not H[x] & ~y} for x in rows]
    assert all(I[x].isdisjoint(I[z]) == bool((H[x] & ~z) or (H[z] & ~x))
               for x in rows for z in rows)
    # Keep only minimal intervals. A discarded interval can be replaced by
    # a smaller one in any disjoint family, without duplicating a member.
    L = [x for x in rows if not any(a < I[x] for a in I)]

    def pack(options):
        return max((1 + pack([z for z in options[i+1:] if I[x].isdisjoint(I[z])])
                    for i, x in enumerate(options)), default=0)

    @cache
    def height(F):
        return max((1 + min(height(Y), height(N)) for i in range(m)
                    if (Y := tuple(x for x in F if H[x] & (1 << i)))
                    and (N := tuple(x for x in F if not x & (1 << i)))), default=0)

    depth = height(tuple(rows))
    assert depth == 2 and H[top] == top
    print(f"rank 2: labels={m}, inputs={len(rows)}, outputs={len(set(H))}, "
          f"minimal intervals={len(L)}, packing={pack(L)}, forced depth={depth}")


def rank_three():
    V = labels(7, 2)
    m = len(V)
    # Test every short omission. On each input use the actual label rule.
    outputs = {}
    for N in subsets(range(m), 2):
        missing = [V[i] for i in N]
        out = {i for i, p in enumerate(V) if survives(p, missing)}
        assert out and not N & out
        outputs[N] = out
    assert all(H <= outputs[N - {i}] for N, H in outputs.items() for i in N)
    assert not any(survives(x, [(a, frozenset()) for a in range(3)]) for x in V)
    trace = [(a, frozenset({0})) for a in range(1, 7)]
    for S in subsets(range(1, 7), 6):
        N = [(0, frozenset({a})) for a in range(1, 7) if a not in S]
        assert {x[0] for x in trace if survives(x, N)} == S
    # For a depth-three tree with first question b, then p on yes,
    # the last question a on yes/no needs a to survive omission of p,
    # and b to survive omission of p and a. On yes/yes some singleton
    # omission c must leave both b and p. Test directly, including
    # witnesses on longer omissions by monotonicity.
    single = [outputs[frozenset([p])] for p in range(m)]
    common = {frozenset([p, b]) for out in single for p, b in combinations(out, 2)}
    possibles = {frozenset([p, b]) for p in range(m) for a in single[p]
                 for b in outputs[frozenset([p, a])]}
    assert possibles and common and possibles.isdisjoint(common)
    # Depth two is attained. Each branch can ask a second question.
    assert any(single[p] and any(p in s for s in single) for p in range(m))
    print(f"rank 3: labels={m}, short omissions={len(outputs)}, traces=64, "
          f"candidate pairs={len(possibles)}, common pairs={len(common)}, forced depth=2")


def lift():
    # Check every pair of ternary words through length four. Use the
    # definition on labels, independently of the projected code columns.
    count = 0
    for r in range(1, 5):
        words = list(product('01*', repeat=r))
        def side(u, a):
            return {i for i, c in enumerate(u) if c == a}
        def row(u):
            upper = set(range(r)) - side(u, '0')
            return [(i, upper - {i}) for i in side(u, '1')]
        for x, y in combinations(words, 2):
            a = bool(side(x, '1') & side(y, '0'))
            b = bool(side(y, '1') & side(x, '0'))
            if a != b:
                assert any(survives(p, row(y)) for p in row(x)) == a
                assert any(survives(p, row(x)) for p in row(y)) == b
                count += 1
    print(f"code lengths 1–4: {count} comparable pairs lift")


if __name__ == "__main__":
    rank_two()
    rank_three()
    lift()
    bound = 1
    for t in range(1, 17):
        bound = 1 + ((1 << t) - 1) * (bound + 1)
    assert 255 * 256 + 1 < 2**16 and bound < 2**137 < 2**256
    print(f"rank 256: B(16)={bound} < 2^137")
