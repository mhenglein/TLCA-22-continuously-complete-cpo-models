"""Checks for counts of empty triangle traces. Python 3.11+, assertions on."""
from collections import Counter
from itertools import product
from math import comb
from random import Random


def bound(r):
    if r <= 3:
        return 4**r
    return 7*3**(r-1)


def total(t):
    return sum(comb(t, r)*bound(r) for r in range(t+1))


def match(x):
    return (x & ((x >> 1) | (x << 2))) & 7


def share(t, rows):
    # Multiply shares by 3^t to work in integers throughout.
    pr = list(product((3, 5, 6), repeat=t))
    weights = dict.fromkeys(pr, 0)
    for y in rows:
        options = []
        for b in y:
            matches = [q for q in (3, 5, 6) if b in (0, q, match(q))]
            assert len(matches) == (3 if not b else 1)
            options.append(matches)
        w = 3**(t-y.count(0))
        for key in product(*options):
            weights[key] += w
    assert sum(weights.values()) == len(rows)*3**t
    assert min(weights.values()) >= bound(t)
    return min(weights.values())


def counter(t):
    # In the nonfull selections a singleton survives only if alone among
    # singletons. A full pair survives only if there is no singleton.
    def f(x):
        s = sum(a.bit_count() == 1 for a in x)
        return tuple(a if s == 0 or s == 1 and a.bit_count() == 1 else match(a) for a in x)
    rows = set()
    for x in product(range(1, 7), repeat=t):
        y = f(x)
        rows.add(y)
        for i, a in enumerate(x):
            if a.bit_count() == 2:
                for c in (1, 2, 4):
                    if c & a:
                        u = f(x[:i]+(c,)+x[i+1:])
                        assert all(v & ~w == 0 for v, w in zip(u, y, strict=True))
    assert len(rows) == 4**t+3**t-t*3**(t-1)
    changes = {f((3,)*i+(1,)+(3,)*(t-1-i)) for i in range(t)}
    assert len(changes) == 1
    print('coincident steps', t, 'traces', len(rows), 'least scaled share', share(t, rows))


def check(t, rng, p):
    # A guarantee of survival on a singleton is an increasing condition
    # on the other t-1 selections. Each condition uses random triggers.
    rules = {(i, a): [] for i in range(t) for a in (1, 2, 4)}
    for (i, a), triggers in rules.items():
        if rng.random() < p:
            for _ in range(1+rng.randrange(3)):
                triggers.append(tuple(0 if j == i else rng.randrange(8) for j in range(t)))

    def answer(x):
        z = list(map(match, x))
        for (i, a), triggers in rules.items():
            if x[i] & a and any(all(s & ~w == 0 for s, w in zip(b, x, strict=True))
                                for b in triggers):
                z[i] |= a
        return tuple(z)

    rows = set()
    for x in product(range(1, 7), repeat=t):
        y = answer(x)
        rows.add(y)
        assert all(y[i] & ~a == 0 and match(a) & ~y[i] == 0 for i, a in enumerate(x))
    return share(t, rows), len(rows)


def tournaments(n):
    v = (1 << n)-1
    pairs = [(i, j) for i in range(n) for j in range(i)]
    groups = Counter()
    least = {}
    for m in range(1 << len(pairs)):
        out = [0]*n
        for e, (i, j) in enumerate(pairs):
            if m >> e & 1:
                i, j = j, i
            out[i] |= 1 << j
        if 0 in out:
            group = 'sink'
        elif any(sum(1 << i for i, b in enumerate(out) if a >> i & 1 and b & ~a == 0) == a
                 for a in range(v+1) if a.bit_count() == 3):
            group = 'terminal triangle'
        else:
            group = 'other'
        good = sum(all(x & ((1 << i) | b) for i, b in enumerate(out)) for x in range(v+1))
        assert good >= (1 << (n-1))
        if group == 'other':
            assert 16*good >= 9*(1 << n)
        groups[group] += 1
        least[group] = min(least.get(group, 1 << n), good)
    print('tournament', n, sorted((g, groups[g], least[g]) for g in groups))


if __name__ == '__main__':
    assert __debug__
    for t in range(10):
        n = total(t)
        if t <= 3:
            assert n == 5**t
        if t >= 4:
            assert n >= 2*4**t
        if t:
            assert n >= 4*total(t-1)
        print('t', t, 'trace bound', n, 'twice baseline', 2*4**t)
    for t in range(2, 6):
        counter(t)
    rng = Random(1742238)
    for t, cases in ((1, 40), (2, 80), (3, 80), (4, 30), (5, 3)):
        data = [check(t, rng, i/(cases-1)) for i in range(cases)]
        print('nonfull', t, 'samples', cases, 'least scaled share', min(s for s, _ in data),
              'least observed', min(n for _, n in data))
    for n in range(1, 7):
        tournaments(n)
