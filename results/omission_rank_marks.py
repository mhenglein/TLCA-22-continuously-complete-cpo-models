"""A040, tournament marks. Exact checks, Python 3.11+, assertions enabled."""
from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random

from chain_control import contractions
from omission_rank_flow import bits, extremals


def partitions(xs):
    if not xs:
        yield ()
        return
    a, *tail = xs
    for p in partitions(tail):
        yield ((a,), *p)
        for i, group in enumerate(p):
            yield (*p[:i], (a, *group), *p[i+1:])


def least(n, blocks):
    # Minimal extensive increasing F constant on the given blocks.
    f = list(range(1 << n))
    while True:
        old = f.copy()
        for group in blocks:
            z = 0
            for s in group:
                z |= f[s]
            for s in group:
                f[s] = z
        for s in range(len(f)):
            for i in bits(s):
                f[s] |= f[s-i]
        if f == old:
            return tuple(f)


def weights(n, tournament):
    v = (1 << n)-1
    out = {a: sum(b for b in bits(v-a) if tournament[a+b] == a) for a in bits(v)}
    law, = extremals(n, 1, tournament)
    w = [sum(law.get(i, 0) for i in bits(s)) for s in range(v+1)]
    for i in bits(v):
        assert w[v-i-out[i]] == w[i]*out[i].bit_count()
    assert w[v] > 0
    return out, w


def direct(k, f, w):
    # No transfers or per-fibre estimates in the test of the inequality.
    rows = set(zip(k, f, strict=True))
    surplus = sum(w[a] for _, a in rows) - len(k)//2*w[-1]
    assert surplus >= 0
    return int(surplus == 0)


def small(n):
    v = (1 << n)-1
    relabel = [tuple(sum(p[i] for i in range(n) if s >> i & 1)
                     for s in range(v+1)) for p in permutations(bits(v))]
    seen = set()
    count = Counter()
    pairs = [s for s in range(v+1) if s.bit_count() == 2]
    laws = {}
    for k in contractions(n):
        if any((x-y).bit_count() > 1 for x, y in enumerate(k)):
            continue
        count['maps'] += 1
        if k in seen:
            continue
        for move in relabel:
            t = list(k)
            for i, y in enumerate(k):
                t[move[i]] = move[y]
            seen.add(tuple(t))
        count['orbits'] += 1
        applicable = set()
        for choices in product(*(bits(k[x]) for x in pairs)):
            if choices not in laws:
                laws[choices] = weights(n, dict(zip(pairs, choices, strict=True)))[1]
            applicable.add(tuple(laws[choices]))
        fibres = defaultdict(list)
        for s, y in enumerate(k):
            fibres[y].append(s)
        parts = [list(partitions(xs)) for xs in fibres.values() if len(xs) > 1]
        for grouping in product(*parts):
            blocks = [g for part in grouping for g in part if len(g) > 1]
            f = least(n, blocks)
            count['partitions'] += 1
            for w in applicable:
                count['equal'] += direct(k, f, w)
                count['tests'] += 1
    assert count['maps'] == len(seen)
    print('complete n', n, dict(count))


def audit(k, f, out, w, counts):
    # Independent direct test above. Additionally replay the proof with integer
    # balances and check the actual row and mark of each individual expenditure.
    v = len(k)-1
    for x, y in enumerate(k):
        assert not y & ~x and not x & ~f[x]
        for i in bits(x):
            assert not k[x-i] & ~y and not f[x-i] & ~f[x]
            assert not out[i] & x or i & y
    counts['equal'] += direct(k, f, w)
    counts['tests'] += 1
    d = list(zip(k, f, strict=True))
    fibres = defaultdict(list)
    for x, row in enumerate(d):
        fibres[row].append(x)
    spent = set()
    pending = {}
    short = 0
    for row, xs in sorted(fibres.items()):
        y, mark = row
        a = sum(x-y for x in xs)
        assert len(xs) == a.bit_count()+(y in xs)
        short += (len(xs)-1)*w[y]
    def spend(i, inputs, bases, cap):
        answers = sorted({d[x] for x in inputs})
        assert len(answers) >= cap
        for z in answers[:cap]:
            assert (i, z) not in spent and z[1] & i
            assert all(x & i == 0 for x in fibres[z])
            assert z[0] & (v-i-out[i]) in bases
            spent.add((i, z))
        return cap*w[i]
    def terminal(z, i, amount, length):
        counts['end'] += 1
        counts['longest'] = max(counts['longest'], length)
        p = k[z]
        assert (z-p).bit_count() == 1 and z & out[i] == 0
        assert amount <= spend(i, (z+t for t in sub(out[i]) if t), (p, z),
                               out[i].bit_count())
    for row, xs in sorted(fibres.items()):
        y, mark = row
        a = sum(x-y for x in xs)
        s, e, length = pending.pop(row, (0, 0, 0))
        assert e <= w[y] and (not s or (y not in xs and a & s))
        need = (len(xs)-1)*w[y]+e
        if not need:
            continue
        t = 0
        if y not in xs:
            t = next((i for i in bits(a) if not out[i] & a), 0)
            if not t and s:
                t = next(i for i in bits(a) if i != s)
        b = a-t
        for i in bits(b):
            r = out[i].bit_count()
            if out[i] & a:
                u = min(bits(out[i] & a))
                need -= spend(i, (y+u+j for j in sub(out[i]-u) if j), (y,),
                              r if r >= 4 else r-1)
            else:
                assert y in xs
                need -= spend(i, (y+j for j in sub(out[i]) if j), (y,), r)
        if need <= 0:
            continue
        assert t
        if s == t:
            counts['sink'] += 1
            terminal(y, t, need, length)
            continue
        u = next((i for i in bits(b) if not out[i] & b), 0)
        if not u:
            u = next(i for i in bits(b) if out[i] & t)
        assert out[u] & t and (s or out[u].bit_count() <= 3)
        z = y+u
        assert need <= w[z] and k[z] == y and f[z] & t
        counts['transfer'] += 1
        if k[z+t] == z:
            assert d[z+t] not in pending
            pending[d[z+t]] = t, need, length+1
        else:
            terminal(z, t, need, length+1)
    assert not pending
    assert sum(w[i] for i, _ in spent) >= short
    counts['spent'] += len(spent)


def sub(x):
    t = x
    while True:
        yield t
        if not t:
            return
        t = (t-1) & x


def trials():
    counts = Counter()
    for out, groups in [
            ({1: 6, 2: 12, 4: 8, 8: 1}, [(3, 5)]),
            ({1: 14, 2: 28, 4: 24, 8: 16, 16: 1}, [(3, 5), (7, 11)])]:
        n = len(out)
        _, w = weights(n, {i+j: i for i, a in out.items() for j in bits(a)})
        k = [sum(i for i in bits(x) if x & out[i]) for x in range(1 << n)]
        f = least(n, groups)
        if n == 4:
            d = list(zip(k, f, strict=True))
            assert d[3] == d[5] == (1, 7)
            available = [(i, (y, mark)) for i in (2, 4) for y, mark in sorted(set(d))
                         if y & (15-i-out[i]) == 1 and mark & i
                         and all(not x & i for x, row in enumerate(d) if row == (y, mark))]
            print('local weights', available, 'available', sum(w[i] for i, _ in available),
                  'required', w[1])
            assert sum(w[i] for i, _ in available) < w[1]
        audit(k, f, out, w, counts)
    print('transfer examples', dict(counts))
    assert counts['longest'] >= 2
    rng = Random(1742201)
    for n in range(4, 10):
        for step in range(80):
            winners = {s: rng.choice(bits(s)) for s in range(1 << n) if s.bit_count() == 2}
            out, w = weights(n, winners)
            k = [0]*(1 << n)
            prob = rng.random()**4
            groups = defaultdict(list)
            for x in range(1 << n):
                k[x] = x if rng.random() < prob else winners.get(x, 0)
                for i in bits(x):
                    k[x] |= k[x-i]
                if rng.random() < 0.75:
                    groups[k[x]].append(x)
            f = least(n, [g for g in groups.values() if len(g) > 1])
            audit(k, f, out, w, counts)
    print('examples and sampled maps', dict(counts))


if __name__ == '__main__':
    trials()
    for dim in range(1, 5):
        small(dim)
