"""Direct checks of the Euler restrictions and the six-name lemma."""
from collections import Counter
from functools import cache
from itertools import combinations


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def inside(x, y):
    return not x & ~y


def patterns(items, k):
    return [sum(s) for r in range(k) for s in combinations(items, r)]


def pairs(k):
    classes = [3 << (2 * i) for i in range(k)]
    full = sum(classes)
    h = {}
    for s in patterns(list(bits(full)), k):
        missed = [b for b in classes if not s & b]
        if s.bit_count() < 2:
            y = full ^ s
        elif s.bit_count() < k - 1:
            y = sum(missed)
        else:
            i = classes.index(missed[0])
            choice = int(bool(s & (1 << (2 * ((i + 1) % k)))))
            y = 1 << (2 * i + choice)
        assert y and not y & s
        assert all(inside(y, h[s ^ x]) for x in bits(s))
        h[s] = y
    q = set(h.values())
    for a in bits(full):
        assert a in q and (full ^ a) in q
        b = next(c for c in classes if c & a) ^ a
        r = {y ^ a for y in q if y & a and y != a}
        assert len(r) + 1 == 2**(k - 1) + 2 * k - 1
        assert {y for y in r if not y & b} == {full ^ a ^ b}
        selector = {y: b if y & b else y & -y for y in r}
        assert all(y & x for y, x in selector.items())
        assert len(set(selector.values())) == 2
    print(f'pairs k={k} inputs={len(h)} rows={len(q)} frequency={len(r)+1}')


def classes():
    names = [1 << i for i in range(8)]
    blocks = [15, 240]
    successor = {1 << i: 1 << (4 * (i // 4) + (i + 1) % 4) for i in range(8)}
    pair, triple = [list(map(sum, combinations(names, n))) for n in (2, 3)]
    allowed = {}
    for p in pair:
        c = sum(successor[i] for i in bits(p)) & ~p
        for block in blocks:
            if not p & block:
                c |= block
        assert not c & p
        allowed[p] = c

    # Each label is given one class, represented by a class-name bit.
    owner = {}
    marker, terminal = {}, {}
    for p in pair:
        marker[p] = 0
        for i in bits(allowed[p]):
            x = 1 << len(owner)
            owner[x] = i
            marker[p] |= x
    for t in triple:
        sets = [allowed[t ^ i] for i in bits(t)]
        assert any(inside(x, y | z) for x, y, z in
                   [sets, sets[1:] + sets[:1], sets[2:] + sets[:2]])
        c = sets[0] & sets[1] & sets[2]
        assert c
        x = 1 << len(owner)
        owner[x] = c & -c
        terminal[t] = x

    full = sum(owner)
    # The class pattern determines the output, including repeated hits.
    h = {0: full}
    for i in names:
        h[i] = sum(x for x in owner if owner[x] != i)
    for p in pair:
        h[p] = marker[p] | sum(x for t, x in terminal.items() if inside(p, t))
        assert sum({owner[x] for x in bits(h[p])}) == allowed[p]
    h.update(terminal)
    for s, y in h.items():
        assert y and all(not owner[x] & s for x in bits(y))
        assert all(inside(y, h[s ^ i]) for i in bits(s))

    q = set(h.values())
    assert len(owner) == 152 and len(q) == len(h) == 93
    f, y = [{h[s] for s in a} for a in (names, pair)]
    assert all(not inside(u, v) and not inside(v, u)
               for part in (f, y) for u, v in combinations(part, 2))
    assert all(not inside(u, v) for u in f for v in y)
    frequencies = Counter()
    tests = 0
    for a in owner:
        star = {w for w in q if w & a}
        frequencies[len(star)] += 1
        assert len(star & f) == 7
        assert star - f - y - {full} == ({a} if a in terminal.values() else set())
        low = star & y
        assert len(low) == (3 if a in terminal.values() else 1)
        # Every nonempty choice of lower neighbors. A center for all F's
        # is still a center after taking any subfamily of the F's.
        for size in range(1, len(low) + 1):
            for rows in combinations(low, size):
                tests += 1
                required = [u for u in star & f if sum(inside(v, u) for v in rows) >= 2]
                assert any(all(inside(v, u) for u in required) for v in rows)
    assert frequencies == {9: 96, 12: 56}
    print(f'classes labels={len(owner)} patterns={len(h)} rows={len(q)} '
          f'frequencies={dict(frequencies)} center_tests={tests}')


def six():
    # Some C has size at least four by 20 > 15 in the putative failure.
    # Fix one such set up to symmetry. Grow entries only when a required
    # intersection inclusion fails, branching over all three possible repairs.
    names = list(bits(63))
    edges = list(map(sum, combinations(names, 2)))
    triangles = [tuple(edges.index(t ^ x) for x in bits(t))
                 for t in map(sum, combinations(names, 3))]

    @cache
    def possible(c):
        choice = None
        for i, j, l in triangles:
            a, b, d = c[i], c[j], c[l]
            if a | b | d == 63:
                return False
            missing = ((i, b & d & ~a), (j, a & d & ~b), (l, a & b & ~d))
            if any(not add for _, add in missing):
                continue
            options = [(e, c[e] | add) for e, add in missing
                       if (c[e] | add).bit_count() <= 4]
            if choice is None or len(options) < len(choice):
                choice = options
        if choice is None:
            return True
        return any(possible(c[:e] + (v,) + c[e+1:]) for e, v in choice)

    edges[0] = 15
    assert not possible(tuple(edges))
    print(f'six names states={possible.cache_info().currsize} counterexamples=0')


if __name__ == '__main__':
    assert __debug__
    for rank in (4, 5, 6):
        pairs(rank)
    classes()
    six()
