"""Direct controls for fractional covers on the tag construction in C025."""
from itertools import combinations
from math import comb
from random import Random


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def layer(v, k):
    return [sum(z) for z in combinations(bits(v), k)]


def subs(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y-1) & x


def intervals(n, s):
    # Project each tagged interval to labels holding s-1 symbols.
    blocks = layer((1 << n)-1, s)
    labels = [(a, k-a) for k in blocks for a in bits(k)]
    ix = {p: 1 << i for i, p in enumerate(labels)}
    cover = {t: sum(1 << i for i, k in enumerate(blocks) if not t & ~k)
             for j in range(s+1) for t in layer((1 << n)-1, j)}
    rows = []
    for i, k in enumerate(blocks):
        for t in subs(k):
            missing = [(a, k-a) for a in bits(t)]
            lo = sum(1 << b for b, (u, h) in enumerate(labels)
                     if all(a & h and not u & c for a, c in missing))
            neg = sum(ix[p] for p in missing)
            assert not lo & neg
            rows.append((lo, neg, i, cover[t]))
    return blocks, labels, rows


def weights(n, s, blocks):
    wts = [(1,)*len(blocks)]
    if n > 2*s:
        wts.append(tuple(0 if k & 1 else 1 for k in blocks))
        wts.append(tuple(s+1+(k % (n-2*s+1)) for k in blocks))
    for w in wts:
        for a in layer((1 << n)-1, s-1):
            ext = [z for k, z in zip(blocks, w) if not a & ~k]
            assert sum(ext) >= (s+1)*max(ext)
    return wts


def direct(n, s, samples=None):
    blocks, labels, rows = intervals(n, s)
    full = (1 << len(labels))-1
    wts = weights(n, s, blocks)
    if samples is None:
        points = range(full+1)
    else:
        rng = Random(2271+100*n+s)
        points = [full, 0]
        for _ in range(samples):
            lo, neg, *_ = rng.choice(rows)
            points.append(lo | (rng.getrandbits(len(labels)) & ~neg))
    stats = [0]*len(wts)
    for y in points:
        must = 0
        counts = [0]*len(blocks)
        for lo, neg, i, cap in rows:
            if not neg & y and lo & y == lo:
                counts[i] += 1
                must |= cap
        # A spare tag outside the n symbols is forced at least on these blocks.
        for j, w in enumerate(wts):
            score = sum(c*z for c, z in zip(counts, w))
            assert score <= sum(w[b.bit_length()-1] for b in bits(must))
            stats[j] = max(score, stats[j])
    print('n', n, 's', s, 'points', len(points), 'maximum scores', stats)


def star():
    for s in range(2, 6):
        for n in range(s, 2*s):
            blocks, labels, rows = intervals(n, s)
            y = sum(1 << i for i, (a, h) in enumerate(labels) if not (a|h) & 1)
            score = sum(not neg & y and lo & y == lo for lo, neg, *_ in rows)
            assert score >= 2*comb(n-1, s-1) > len(blocks)
        print('s', s, 'n', n, 'overload', score, '>', len(blocks))


def prescribed():
    # n=13, r=3, x=(1,{2,4,8}). Check the largest missing list with
    # each feasible choice of its tag set and union of held symbols.
    v = (1 << 13)-1
    a = 14
    labels = [(b, h) for b in bits(v) for j in range(4) for h in layer(v-b, j)]
    top = (1 << len(labels))-1

    def select(pred):
        return sum(1 << i for i, (b, h) in enumerate(labels) if pred(b, h))

    holds = {c: select(lambda b, h: h & c) for c in bits(v)}
    tags = {c: select(lambda b, h: b == c) for c in bits(v)}
    candidate = [top] + [holds[c] for c in bits(a)]
    candidate += [select(lambda b, h: not b & a),
                  select(lambda b, h: (h & a).bit_count() >= 2)]
    x = 1 << labels.index((1, a))
    assert len(set(candidate)) == 6 and all(x & p for p in candidate)
    tests = 0
    for u in subs(v-1):
        unheld = 0
        for c in bits(v-u):
            unheld |= holds[c]
        allowed = top
        for c in bits(u):
            allowed &= ~tags[c]
        for t in subs(a):
            neg = 0
            lo = allowed
            for c in bits(t):
                neg |= tags[c] & ~unheld
                lo &= holds[c]
            if any(not neg & holds[c] for c in bits(u)):
                continue
            assert lo & x and not neg & x
            assert all(neg & tags[c] for c in bits(t))
            assert any(p & lo == lo and not p & neg for p in candidate)
            tests += 1
    print('prescribed label on', len(labels), 'labels, feasible groups', tests,
          'points', len(candidate), '<', 8)


if __name__ == '__main__':
    assert __debug__
    direct(4, 2)
    direct(6, 3, 1000)
    direct(7, 3, 1000)
    direct(9, 4, 500)
    star()
    prescribed()
