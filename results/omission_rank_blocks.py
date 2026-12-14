"""Direct small checks of the mixed proof. All ordered mixed graphs of 2 or 3 vertices.
The final core then has size at most two. Longer cycles are tested separately below.
"""
import itertools
from collections import Counter
from functools import lru_cache
results = Counter()


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def subsets(mask):
    s = mask
    while s:
        yield s
        s = (s - 1) & mask
    yield 0


def first_bits(mask, p):
    b = 0
    for j in range(p):
        t = mask & -mask
        assert t
        b |= t
        mask ^= t
    return b


def instance(B, edges):
    n = len(B)
    allv = (1 << n) - 1
    vertices = list(bits(allv))
    blocks = {}
    full = 0
    c = {}
    h = {}
    b = {}
    preds = {}
    succ = {}
    for i, (w, a) in zip(vertices, B):
        mask = (1 << w) - 1 << full.bit_count()
        full |= mask
        blocks[i] = mask
        c[i] = a - 1
        b[i] = w - a + 1
        h[i] = w if b[i] == 1 else c[i]
        succ[i] = edges >> n * (i.bit_length() - 1) & allv
    for i in vertices:
        preds[i] = sum((t for t in vertices if succ[t] & i))

    @lru_cache(None)
    def labels(V):
        return sum((blocks[i] for i in bits(V)))

    @lru_cache(None)
    def active(X):
        return sum((i for i in vertices if (blocks[i] & X).bit_count() > c[i]))

    @lru_cache(None)
    def covered(A):
        return sum((i for i in vertices if preds[i] & A))

    def output(X, M):
        return X & labels(covered(active(X)) | M)

    @lru_cache(None)
    def maximum(V, M, G):
        assert all((min((h[i] for i in bits(P))) <= r for P, r in G))
        return max((X.bit_count() + sum((r for P, r in G if not P & active(X))) for X in subsets(labels(V)) if output(X, M) == 0))

    @lru_cache(None)
    def pack(V, M, G, j, one=False):
        msk = labels(V)
        m = msk.bit_count()
        assert 0 <= j <= max(0, m - maximum(V, M, G))
        assert not one or (M == 0 and (not G) and (j > 0))

        def checked(F):
            # Test actual rows of the intervals and every guard, without
            # assuming the budget inequalities proved in the note.
            F = tuple(F)
            seen = 0
            joint = msk
            ties = 0
            assert len(F) >= 1 << j - int(one)
            for X in F:
                assert X & ~msk == 0
                assert all((P & active(X) for P, r in G))
                Y = output(X, M)
                joint &= Y
                assert (msk ^ X).bit_count() <= j
                ties += int((msk ^ X).bit_count() == j)
                for Z in subsets(X ^ Y):
                    bit = 1 << (Y | Z)
                    assert not seen & bit
                    seen |= bit
            assert ties <= 1 - int(one)
            assert not one or joint
            results['checks'] += 1
            return F
        if j == 0:
            return checked([msk])
        high = [i for i in bits(V) if blocks[i].bit_count() > 1]

        def lift(Xs, Ys):
            return checked((x | y for x in Xs for y in Ys))

        def cube(L, p, keep=False):
            vary = first_bits(L, p)
            if keep:
                assert p > 0
                vary ^= vary & -vary
            return [L ^ z for z in subsets(vary)]

        def source(v):
            results['source'] += 1
            R = V ^ v
            A = R & succ[v]
            if one:
                if not A:
                    return lift([blocks[v]], pack(R, 0, (), j, True))
                p = min(j, labels(A).bit_count())
                return lift([blocks[v] | x for x in cube(labels(A), p, True)], pack(R ^ A, 0, (), j - p))
            return lift([blocks[v]], pack(R, (M | A) & R, tuple(((P, r) for P, r in G if not P & v)), j))
        # Remove an eligible maximal block, or solve the closed full pair.
        if high:
            H = max((h[i] for i in high))
            B = sum((i for i in high if h[i] == H))
            for v in bits(B):
                R = V ^ v
                P = preds[v] & R
                J = tuple(((A & ~v, r) for A, r in G if A & ~v))
                s = sum((r for A, r in G if A == v))
                w = blocks[v].bit_count()
                if M & v or any((h[i] <= c[v] for i in bits(P))):
                    results['free'] += 1
                    if M & v:
                        results['marked'] += 1
                    else:
                        J += ((P, c[v]),)
                    t = w - s
                    active_only = s > 0
                elif not P and (not preds[v] & v):
                    return source(v)
                elif not P:
                    results['loop'] += 1
                    t = b[v] - s
                    active_only = b[v] > 1 or s > 0
                else:
                    continue
                p = min(j, max(t, 0))
                if active_only and p == b[v]:
                    choices = [x for x in subsets(blocks[v]) if active(x) & v and (not one or x & (blocks[v] & -blocks[v]))]
                else:
                    choices = cube(blocks[v], p, one)
                if s:
                    results['activated'] += 1
                return lift(choices, pack(R, M & R, J, j - p))
            assert B.bit_count() == 2 and all((preds[v] & (B ^ v) for v in bits(B)))
            results['core'] += 1
            s = sum((r for A, r in G if not A & ~B))
            J = tuple(((A & ~B, r) for A, r in G if A & ~B))
            p = min(j, max(0, 2 - s))
            assert p == 0 or not s
            v = B & -B
            choices = [blocks[v] | x for x in cube(blocks[B ^ v], p, one)]
            return lift(choices, pack(V ^ B, M & ~B, J, j - p))
        # Singleton split, with a guard on the predecessors if needed.
        v = V & -V
        R = V ^ v
        J = tuple(((A, r) for A, r in G if not A & v))
        P = preds[v] & V
        if not P and (not M & v):
            return source(v)
        if any((A == v for A, r in G)):
            results['guard_skip'] += 1
            return lift([blocks[v]], pack(R, (M | succ[v]) & R, J, j))
        results['split'] += 1
        if not (M | P) & v:
            J += ((P, 1),)
        yes = [blocks[v] | y for y in pack(R, (M | succ[v]) & R, J, j - 1)]
        if one:
            return checked(yes)
        return checked(yes + list(pack(R, M & R, tuple(((A & ~v, r) for A, r in G)), j - 1)))
    d = maximum(allv, 0, ())
    assert d == max(((X ^ output(X, 0)).bit_count() for X in subsets(full)))
    results['graphs'] += 1
    for j in range(full.bit_count() - d + 1):
        pack(allv, 0, (), j)
        if j:
            pack(allv, 0, (), j, True)
    for f in [labels, active, covered, maximum, pack]:
        f.cache_clear()


def small_mixed():
    for n in [2, 3]:
        for B in itertools.product([(1, 1), (2, 2), (3, 2), (3, 3)], repeat=n):
            if not 0 < B.count((1, 1)) < n:
                continue
            for edges in range(1 << n * n):
                instance(B, edges)
    print(results)


def full_cycles():
    """Two distinguished labels per block, with at most two off-cycle vertices."""
    def pack(parents, length, one=False, parity=None):
        choices = []
        for i in range(len(parents)):
            if i >= length:
                choices.append((1, 2, 3))
            elif length == 1:
                choices.append((3,) if one else (2, 3))
            else:
                choices.append((3,) if i % 2 == parity else (0, 1, 2, 3))
        out = []
        for selected in itertools.product(*choices):
            if one and (selected[length-1] != 3 or not selected[0] & 1):
                continue
            if any(i != p and selected[i] != 3 and selected[p] != 3
                   for i, p in enumerate(parents)):
                continue
            x = sum(a << (2*j) for j, a in enumerate(selected))
            y = sum(selected[j] << (2*j) for j, p in enumerate(parents)
                    if selected[p] == 3)
            out.append((x, y))
        return out

    checks = rows = 0
    for length in range(1, 8):
        cycle = [(j-1) % length for j in range(length)]
        for extra in ([], [0], [0, 0], [length-1, length]):
            parents = cycle + extra
            n = len(parents)
            for one in [False, True]:
                if one or length % 2:
                    selected = pack(parents, length, one)
                else:
                    selected = max((pack(parents, length, parity=p)
                                    for p in (0, 1)), key=len)
                    if sum(x.bit_count() == n for x, _ in selected) > 1:
                        selected = [(x, y) for x, y in selected if x.bit_count() > n]
                assert len(selected) >= 2**(n-one)
                assert sum(x.bit_count() == n for x, _ in selected) <= 1-one
                seen = set()
                for x, y in selected:
                    assert x.bit_count() >= n and not y & ~x
                    assert not one or y & 1
                    for z in subsets(x ^ y):
                        assert y | z not in seen
                        seen.add(y | z)
                rows += len(selected)
                checks += 1
    print("Full thresholds, cycle lengths 1 through 7.",
          checks, "packings with", rows, "intervals.")


if __name__ == "__main__":
    small_mixed()
    full_cycles()
