"""Integer checks for notes/2026-12-15-a040-cubic.md, Python 3.12.4."""

from itertools import combinations
from math import comb


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def check(k):
    parts = [sum(1 << i for i in range(j, k, 3)) for j in range(3)]
    classes = {i: 0 for i in bits((1 << k) - 1)}
    types, terms, graphs = [], [], []
    m = 0
    for j, P in enumerate(parts):
        for T in range(P):
            if T & ~P:
                continue
            sign = (-1)**((P ^ T).bit_count()-1)
            labels = []
            for i in bits(P ^ T):
                for _ in range(5):
                    x = 1 << m
                    m += 1
                    classes[i] |= x
                    labels.append(x)
            A = sum(labels)
            types.append((j, P, T, A, labels[0], sign))
            for u, x in enumerate(labels):
                mates = labels[u-1] | labels[u-2]
                assert mates & x == 0 and mates.bit_count() == 2
                terms.append((x, mates, 1-(sign if not u else 0)))
            edges = [x | y for x, y in zip(labels, labels[1:])]
            if sign == -1:
                edges.extend((labels[0] | labels[-1], labels[0] | labels[2]))
            assert len(set(edges)) == len(edges)
            graphs.append((j, A, edges))
    V = (1 << m) - 1
    assert sum(classes.values()) == V
    N = 5 << (k//3-1)
    assert N >= k and m <= 2*k*N <= comb(2*N, k-1)

    # Reserve an input of size k-1 for each singleton row.
    terminal = {}
    for j, P, T, A, _, _ in types:
        available = sum(C for i, C in classes.items() if not (P & i))
        assert available.bit_count() >= 2*N
        choices = combinations(bits(available), k-1)
        for x in bits(A):
            S = next(s for s in map(sum, choices) if s not in terminal)
            terminal[S] = x
    assert len(terminal) == m

    def hit(S):
        return sum(i for i, C in classes.items() if C & S)

    rows = {}
    for r in range(1 << k):
        if r.bit_count() >= k:
            continue
        Y = sum(A for _, P, T, A, _, _ in types if not (P & r & ~T))
        rows[r] = Y
        assert hit(Y) == ((1 << k)-1) ^ r
        assert all(Y & ~rows[r ^ i] == 0 for i in bits(r))
    assert all(x & rows[hit(S)] for S, x in terminal.items())

    image = {0, V}
    for x in bits(V):
        image.update((x, V ^ x))
    image.update(Y for r, Y in rows.items() if 1 <= r.bit_count() <= k-2)
    assert len(image) == 2**k + 2*m - k
    for Y in image:
        linear = [0]*3
        for j, _, _, _, rep, w in types:
            if Y & rep:
                linear[j] += w
        a, b, c = linear
        val = 1-(1-a)*(1-b)*(1-c)
        val += sum(w for x, mates, w in terms if Y & x and not Y & mates)
        euler = [0]*3
        for j, A, edges in graphs:
            euler[j] += (Y & A).bit_count() - sum(E & Y == E for E in edges)
        l, q, t = euler
        assert val == 1-(1-l)*(1-q)*(1-t) == int(bool(Y))

    tested = 0
    if k <= 5:
        h = {0: V}
        for size in range(1, k):
            for S in map(sum, combinations(bits(V), size)):
                if size == 1:
                    Y = V ^ S
                elif size < k-1:
                    Y = rows[hit(S)]
                else:
                    Y = terminal.get(S, rows[hit(S)] & -rows[hit(S)])
                assert Y and not Y & S
                assert all(Y & ~h[S ^ x] == 0 for x in bits(S))
                h[S] = Y
        assert set(h.values()) == image - {0}
        tested = len(h)
    print(k, m, len(image), len(terminal), tested)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("rank labels image terminals all-short-inputs-tested")
    for rank in range(4, 13):
        check(rank)
