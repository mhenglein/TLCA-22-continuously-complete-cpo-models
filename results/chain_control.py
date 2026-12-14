"""Checks for the two path counts and the small contraction controls in A030."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def path_cost(u, covers):
    def at(t):
        if not t or not u[t]:
            return F(1)
        j = t-1 if covers else t
        return (u[t-1] if covers else 1)*prod(F(a, a-u[t]) for a in u[:j])
    return sum(at(t) for t in range(len(u)))


def walk(m, k, C, covers, check_child=False):
    """Exhaust paths, checking the comparison probabilities at every target."""
    full = (1 << m)-1
    earned = {}
    def visit(S, path, weights, prob):
        D = C(S)
        if D == full:
            assert len(path) == k
            return
        options = [(S | (1 << x), C(S | (1 << x))) for x in range(m)
                   if not (S if covers else D) & (1 << x)]
        if covers:
            maximal = {B: T for T, B in options
                       if not any(B != E and B | E == E for _, E in options)}
            # A minimum cover, using one representative per maximal value.
            options = next([(maximal[B], B) for B in bs]
                           for n in range(1, len(maximal)+1)
                           for bs in combinations(maximal, n)
                           if all(any(B & (1 << i) for B in bs) for i in range(m)))
        u = len(options)
        assert not weights or u < weights[-1]
        counts = [sum(B | D == D for _, B in row) for row in path]
        if covers:
            assert not counts or counts[-1] == 1
            assert all(c <= a-u for c, a in zip(counts, weights, strict=True))
        elif not check_child:
            counts = [sum(T | D == D for T, _ in row) for row in path]
            assert all(c == a-u for c, a in zip(counts, weights, strict=True))
        earned[D] = earned.get(D, F()) + prob*prod(
            F(a, c) for a, c in zip(weights, counts, strict=True))
        for T, _ in options:
            visit(T, path+[options], weights+[u], prob/u)
    visit(0, [], [], F(1))
    assert all(0 < x <= 1 for x in earned.values())
    return 1+sum(earned.values())


def paths():
    for k in range(2, 7):
        for covers in (False, True):
            assert walk(k, k, lambda s: s, covers) == 2**k
            assert path_cost(list(range(k, -1, -1)), covers) == 2**k
    assert path_cost([5, 4, 2, 1, 0], False) == F(41, 3)
    assert path_cost([5, 3, 2, 1, 0], True) == F(63, 4)
    print("Identity ranks 2 to 6. Relaxed vectors give 41/3 and 63/4 below 16.")
    def first(S):
        if S.bit_count() < 2:
            return S
        return 31 if S.bit_count() >= 4 else S | ((S+1) & ~S)
    assert len({first(S) for S in range(32)}) == 17
    assert all(S & first(S) == S and all(first(S) | first(S | (1 << i))
               == first(S | (1 << i)) for i in range(5)) for S in range(32))
    scores = [walk(5, 4, first, False), walk(5, 4, first, False, True),
              walk(5, 4, first, True)]
    print("First missing label, rank 4. Image including top 17, scores", *scores)
    assert max(scores) < 16
    full = (1 << 7)-1
    def cycles(S):
        if S.bit_count() < 2:
            return S
        if S.bit_count() >= 5:
            return full
        return S | sum(1 << (3*(i//3)+(i+1)%3) for i in range(6) if S & (1 << i))
    total = len({cycles(S) for S in range(128)})
    print("Two disjoint triangles, rank 5. Image including top", total,
          "weighted visits", walk(7, 5, cycles, False), walk(7, 5, cycles, False, True),
          walk(7, 5, cycles, True))


def contractions(m):
    """Each output bit is an arbitrary upset among inputs containing it."""
    bits = [1 << i for i in range(m)]
    full = range(1 << m)
    def choices(b):
        basis = [x for x in full if b & x]
        for mask in range(1 << len(basis)):
            good = {x for j, x in enumerate(basis) if mask >> j & 1}
            if all(x | a in good for x in good for a in bits):
                yield tuple(b if x in good else 0 for x in full)
    for rows in product(*(choices(b) for b in bits)):
        yield tuple(map(sum, zip(*rows, strict=True)))


def small():
    for m in range(1, 5):
        low = [2**m]*(m+1)
        tested = set()
        for t, H in enumerate(contractions(m), 1):
            d = max(x.bit_count() - y.bit_count() for x, y in enumerate(H))
            image = set(H)
            low[d] = min(low[d], len(image))
            # Weighted polynomial of the extensive complement.
            hist = tuple(sum(m-y.bit_count() == j for y in image) for j in range(m+1))
            if (d, hist) not in tested:
                for z in (F(1, 4), F(1, 2), F(3, 4), F(1)):
                    assert sum(c*z**j for j, c in enumerate(hist)) >= z**d*(1+z)**(m-d)
                tested.add((d, hist))
        assert low == [2**(m-d) for d in range(m+1)]
        print(m, "labels", t, "contractions. Minima by loss", *low)
    # Delete the lowest set bit. Entropy counts the fibre sizes.
    out = [s & (s-1) for s in range(8)]
    assert sorted(out.count(y) for y in set(out)) == [1, 1, 2, 4]
    H = (0, 0, 0, 1, 0, 4, 2, 7)
    assert H in contractions(3)
    assert len(set(H)) == 5 and max(s.bit_count()-H[s].bit_count() for s in range(8)) == 1
    for fixed in (1, 2, 4):
        for value in (0, fixed):
            assert any(not H[value | free] & free for free in (1, 2, 4) if free != fixed)
    print("Three labels. Output entropy for uniform input 7/4. No fully retained face in the cycle.")


if __name__ == "__main__":
    paths()
    small()
