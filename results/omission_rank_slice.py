"""A040 layer projection, masks for labels and sets. Python 3.11+."""
from itertools import product
from collections import Counter


def bits(s):
    while s:
        i = s & -s
        yield i
        s -= i


def subs(s):
    x = s
    while True:
        yield x
        if not x:
            break
        x = (x-1) & s


def check(h, v, k):
    assert set(h) == {x for x in subs(v) if x.bit_count() < k}
    for s, y in h.items():
        assert y and not y & s and not y & ~v
        assert all(not y & ~h[s-i] for i in bits(s))


def compute(h, k, w, a, b, brute=False):
    r = w.bit_count()-k
    part = {s: y for s, y in h.items() if not s & ~w}
    late = {s: y for s, y in part.items() if s.bit_count() >= a}
    cap = {y: w for y in late.values()}
    for s, y in late.items():
        if s.bit_count() <= b:
            cap[y] &= y
    up = {y: set() for y in cap}
    for s, y in late.items():
        if s.bit_count() > a:
            up[y].update(late[s-i] for i in bits(s))
    for y in sorted(cap, key=int.bit_count, reverse=True):
        for z in up[y]:
            cap[y] &= cap[z]
        assert not (y & w) & ~cap[y]
    for s, y in late.items():
        assert not cap[y] & s
        if s.bit_count() <= b:
            assert cap[y] == y & w
    minimal = set(cap)
    for y in up:
        minimal -= up[y]-{y}
    anchors = {y: cap[y] for y in minimal if not y & w}
    assert all(any(s.bit_count() == k-1 and t == y for s, t in late.items())
               for y in minimal)
    if brute:
        # Directly try all assignments constant on the late rows, checking
        # the possible extras and the greatest values in the transition test.
        names = sorted(cap)
        allowed = {}
        for y in names:
            allowed[y] = [z for z in subs(w)
                          if not (y & w) & ~z and
                          all(not z & s and (s.bit_count() > b or z == y & w)
                              for s, t in late.items() if t == y)]
        possible = False
        for vals in product(*(allowed[y] for y in names)):
            d = dict(zip(names, vals, strict=True))
            if all(not d[y] & ~d[late[s-i]] for s, y in late.items()
                   if s.bit_count() > a for i in bits(s)):
                assert all(not z & ~cap[y] for y, z in d.items())
                possible |= all(vals)
        assert possible == all(anchors.values())
    if not all(anchors.values()):
        return None
    chosen = {y: x & -x for y, x in anchors.items()}
    extra = {y: chosen.get(y, 0) for y in cap}
    for y in sorted(cap, key=int.bit_count):
        for z in up[y]:
            extra[z] |= extra[y]
    ans = {s: (y & w) | (extra[y] if s in late else 0) for s, y in part.items()}
    check(ans, w, k)
    images = {y: {ans[s] for s, z in part.items() if z == y} for y in set(part.values())}
    split = sum(len(f) > 1 for f in images.values())
    assert all(len(f) <= 2 for f in images.values())
    assert len(set(ans.values())) <= len(images)+split
    if b-a+1 >= r-1:
        assert not split
    if r <= 2:
        assert len(set(part.values())) >= 2**k-1
        omitted = Counter(i for y in set(part.values()) for i in bits(y & w))
        assert sum(c >= 2**(k-1) for c in omitted.values()) >= k-len(set(chosen.values()))
    return ans, images, cap


def nonlocal_choice():
    v, w, k = 63, 15, 4
    h = {}
    for s in subs(v):
        if s.bit_count() >= k:
            continue
        y = w & ~s
        if not s & ~w:
            if s == 14:
                y = 48
            elif s.bit_count() <= 1 or s.bit_count() == 2 and not s & 1:
                y |= 48
            elif s.bit_count() == 2:
                y |= 16 if s == 3 else 32
        h[s] = y
    check(h, v, k)
    g, _, cap = compute(h, k, w, 2, 2, True)
    assert cap[48] == 1 and all(y == w-s for s, y in g.items())
    for x in (16, 32):
        assert all(any(x & h[s] and i & s for s in subs(w) if s.bit_count() == 2)
                   for i in bits(w))
    print('no single-label substitution', 'original', len(set(h.values())),
          'projection', len(set(g.values())), 'allowed at mask 48', cap[48])


def split_example():
    v, w, k = 511, 255, 5
    h = {}
    for s in subs(v):
        if s.bit_count() >= k:
            continue
        y = w & ~s
        if s & 1:
            y &= ~14
        if s == 1 or not s & 257 and (s & 240).bit_count() <= 1:
            y |= 256
        if s & 14 == 14:
            y &= ~1
            if s & 240:
                y = 256
        h[s] = y
    check(h, v, k)
    g, images, cap = compute(h, k, w, 2, 2)
    assert h[1] == h[14] == 496 and cap[256] == 1
    assert g[1] == 240 and g[14] == 241
    print('forced split of mask 496', sorted(images[496]), 'cap of mask 256', cap[256])


def examples():
    for t in range(1, 4):
        k = 2*t
        v = (1 << (3*t))-1
        beat = {a << (3*i): b << (3*i) for i in range(t)
                for a, b in ((1, 2), (2, 4), (4, 1))}
        h = {s: sum(a for a in bits(v-s) if not beat[a] & s)
             for s in subs(v) if s.bit_count() < k}
        check(h, v, k)
        tally = 0
        for w in subs(v):
            if w == v or w.bit_count() < k:
                continue
            bad = next(s for s in subs(w) if s.bit_count() == k-1 and not h[s] & w)
            for a in range(1, k):
                assert all(any(not i & h[u] for u in subs(bad) if u.bit_count() == a)
                           for i in bits(w))
                assert compute(h, k, w, a, a) is None
                tally += 1
        print('cycles', t, 'proper sections failing at every cut', tally)


def small():
    tally = Counter()
    k = 3
    # Exhaust the four-label case, then use a stride at five labels.
    for m, stride in ((4, 1), (5, 317)):
        v = (1 << m)-1
        edges = [x for x in subs(v) if x.bit_count() == m-k+1]
        pool = [list(bits(x)) for x in edges]
        for j, chosen in enumerate(product(*pool)):
            if j % stride:
                continue
            h = {}
            for s in subs(v):
                if s.bit_count() < k:
                    y = 0
                    for e, i in zip(edges, chosen, strict=True):
                        if not e & s:
                            y |= i
                    h[s] = y
            check(h, v, k)
            for w in subs(v):
                if w == v or w.bit_count() < k:
                    continue
                for a, b in ((1, 1), (1, 2), (2, 2)):
                    z = compute(h, k, w, a, b, m == 4)
                    tally[m, z is not None] += 1
    print('winner sections', sorted(tally.items()))


if __name__ == '__main__':
    assert __debug__
    nonlocal_choice()
    split_example()
    examples()
    small()
