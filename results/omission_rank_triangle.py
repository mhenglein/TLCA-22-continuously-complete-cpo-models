"""Independent finite checks for the marked three-cycle argument. Python 3.11+."""
from collections import Counter
from itertools import product
from math import prod


def subsets(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x-1) & mask


def partitions(n):
    """Generate restricted growth words, one for each equivalence relation."""
    def extend(p, blocks):
        if len(p) == n:
            yield p
            return
        for i in range(blocks+1):
            yield from extend(p+(i,), max(i+1, blocks))
    yield from extend((), 0)


def close(p, initial):
    """Least family increasing under inclusion and constant on each class."""
    f = initial.copy()
    while True:
        old = f.copy()
        for x in f:
            for y in f:
                if y & ~x == 0 or p[x] == p[y]:
                    f[x] |= f[y]
        if old == f:
            return f


def faces():
    v = 7
    bits = (1, 2, 4)
    groups = list(partitions(4))
    visits = kept = 0
    counts = Counter()
    for word in partitions(8):
        visits += 1
        root = close(word, {x: sum(1 << t for t in subsets(x)) for x in range(8)})
        h = len(set(word))
        assert len(set(root.values())) <= h
        if len(set(root.values())) < h:
            continue
        kept += 1
        lists = []
        for i in bits:
            ground = list(subsets(v-i))
            options = set()
            for q in groups:
                p = dict(zip(ground, q, strict=True))
                f = close(p, {s: root[s] for s in ground})
                c = len({d for d in f.values() if d >> i & 1})
                pairs = lower_pairs = larger = 0
                for j in bits:
                    if i == j:
                        continue
                    z = f[v-i-j]
                    if z >> (i+j) & 1:
                        pairs |= 1 << (i+j)
                    if f[0] >> (i+j) & 1:
                        lower_pairs |= 1 << (i+j)
                    if z >> v & 1:
                        larger |= 1 << (i+j)
                options.add((c, pairs, lower_pairs, larger, f[0] >> v & 1))
            lists.append(options)

        def lower(choices):
            ans = h
            pairs = lower_pairs = larger = final = 0
            for c, p, l, u, w in choices:
                lower_pairs |= l
                ans += c
                pairs |= p
                larger |= u
                final |= w
            return ans + pairs.bit_count() + int(bool(final or lower_pairs & larger))

        least = min(map(lower, product(*lists)))
        assert least >= 8
        counts[least] += 1
    print('root partitions', visits, 'surviving', kept, 'lower bounds', sorted(counts.items()))
    assert visits == 4140 and kept == 880


def cycles(t, kind):
    """Use no exterior labels. The fixed labels are indexed by words."""
    v = (1 << (3*t))-1
    words = [sum(w) for w in product(*[[i << (3*r) for i in (1, 2, 4)]
                                       for r in range(t)])]
    n = len(words)
    d = n+t-1
    k = 2*t+1
    all_c = (1 << n)-1
    low = []
    marks = []
    for x in range(v+1):
        y = 0
        for r in range(t):
            for i, j in ((1, 2), (2, 4), (4, 1)):
                if (x >> (3*r)) & (i+j) == i+j:
                    y |= i << (3*r)
        f = x
        if kind == 'merge' and x & (v-6) == v-6:
            # Bit 1 and every other block full.
            y |= 1
            f |= 2
        m = sum(1 << a for a, word in enumerate(words) if word & ~f == 0)
        if kind == 'extra' and x & 7 == 7:
            m |= 1
        for i in range(3*t):
            if x >> i & 1:
                assert not low[x-(1 << i)] & ~y
                assert not marks[x-(1 << i)] & ~m
        low.append(y)
        marks.append(m)
    # Hold all fixed labels present to form the slice.
    assert all(marks[word] == 1 << a and not low[word] for a, word in enumerate(words))

    def row(b, x):
        if b+x.bit_count() <= d:
            return 0, 0
        return low[x], marks[x] if b == n else 0

    image = set()
    for b in range(n+1):
        for x in range(v+1):
            y, m = row(b, x)
            image.add((y, m))
            assert not y & ~x and (b == n or m == 0) and 0 <= m <= all_c
            assert x.bit_count()+b-y.bit_count()-m.bit_count() <= d
            assert bool(m or y) == (b+x.bit_count() > d)
            prev = [row(b-1, x)] if b else []
            prev += [row(b, x-(1 << r)) for r in range(3*t) if x >> r & 1]
            assert all(not u & ~y and not s & ~m for u, s in prev)
    freq = [sum(m >> a & 1 for _, m in image) for a in range(n)]
    assert sum(freq) >= n * 2**(k-1)
    if kind != 'extra':
        assert sum(freq) == n * 2**(k-1)
    if kind == 'extra':
        assert any(m and m.bit_count() <
                   prod(len({(word >> (3*r)) & 7 for a, word in enumerate(words)
                             if m >> a & 1}) for r in range(t)) for _, m in image)
    # The rank-five examples have only 15 labels. Test all d-sets directly.
    passing = 0
    if t == 2:
        for b in range(n+1):
            for x in range(v+1):
                if b+x.bit_count() != d:
                    continue
                for c in subsets(all_c):
                    if c.bit_count() != b:
                        continue
                    add = [1 << i for i in range(3*t+n) if not (x | (c << (3*t))) >> i & 1]
                    for i, j in product(add, repeat=2):
                        if i >= j:
                            continue
                        a = i+j
                        y, m = row(b+(a >> (3*t)).bit_count(), x | (a & v))
                        if not (y | (m << (3*t))) & a:
                            break
                    else:
                        passing += 1
        if kind == 'plain':
            assert passing == 0
    print('cycles', t, kind, 'proper', len(image)-1, 'counts', sorted(Counter(freq).items()),
          'passing d-sets', passing if t == 2 else 'not tested')


if __name__ == '__main__':
    assert __debug__
    faces()
    for case in ('plain', 'merge', 'extra'):
        cycles(2, case)
    cycles(3, 'plain')
