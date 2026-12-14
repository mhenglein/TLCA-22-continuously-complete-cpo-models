"""Exact checks for merging two labels at loss three, using integer subsets."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

def bits(s):
    return [1<<j for j in range(s.bit_length()) if s & (1<<j)]

def sets(s, r):
    return list(map(sum, combinations(bits(s), r)))

def valid(h, v, d):
    assert set(h) == set(range(v+1))
    for a,b in h.items():
        assert not b & ~a and (a^b).bit_count() <= d
        assert all(not b & ~h[a|i] for i in bits(v^a))

def table(v, wins):
    return {a: union(y for x,y in wins.items() if x & a == x) for a in range(v+1)}

def union(xs):
    z = 0
    for x in xs:
        z |= x
    return z

def roots(k, h):
    # Explicit forced membership questions, both answers possible at each split.
    @cache
    def split(no, yes, d):
        if not d:
            return any(not x & no and not yes & ~out for x,out in h.items())
        return any(split(no|i,yes,d-1) and split(no,yes|i,d-1)
                   for i in bits(max(h) & ~(yes|no)))
    bad = sum(i for i in bits(max(h)) if
              not (split(0,i,k-1) and split(i,0,k-1)))
    split.cache_clear()
    assert bad.bit_count() <= 2
    return bad

def check(m, h, data):
    v = (1<<m)-1
    k = m-3
    valid(h,v,3)
    large = {a:b for a,b in h.items() if a.bit_count()>=4}
    rows = set(large.values())
    assert 0 not in rows
    # Direct count, independent of both quotient construction and roots.
    assert len(rows) >= (1<<k)-1
    high = sum(i for i in bits(v) if sum(bool(b&i) for b in rows) >= 1<<(k-1))
    assert high.bit_count() >= k
    data['maps'] += 1
    exc = []
    good = []
    for t in sets(v,3):
        if all(i & large[t|i] for i in bits(v^t)):
            good.append(t)
        if not any(all(j & large[t|i] for i in bits(v^t)) for j in bits(t)):
            exc.append(t)
    hits = [p for p in sets(v,2) if all(p & t for t in exc)]
    data['good'] += bool(good)
    data['hit'] += bool(hits)
    anypair = False
    for p in sets(v,2):
        # Rename the merged bit last. Keep the other original bits in order.
        u = v ^ p
        z = 1<<(m-2)
        def merge(b):
            return (z if b & p else 0) | sum(1<<j for j,i in enumerate(bits(u)) if b&i)
        def expand(a):
            return (p if a & z else 0) | sum(i for j,i in enumerate(bits(u)) if a & (1<<j))
        choices = {}
        for t in sets(u,3):
            choices[t] = [i for i in bits(t) if i & large[t|p] and
                          all(i & large[t|j] for j in bits(u^t)) and
                          any(i & b and not b & ~t for b in rows)]
        if not all(choices.values()):
            assert good or p not in hits
            continue
        anypair = True
        data['pairs'] += 1
        q = {}
        for a in range(2*z):
            b = expand(a)
            if a.bit_count() < 3:
                q[a] = 0
            elif b.bit_count() == 3:
                q[a] = merge(choices[b][0])
            else:
                q[a] = merge(large[b])
        valid(q,2*z-1,2)
        rr = {merge(b) for b in rows} | {0}
        assert all(any(not b & ~r and not r & ~a for r in rr) for a,b in q.items())
        bad = roots(k,q)
        assert not expand((z-1) & ~bad) & ~high
        if not bad & z and bad.bit_count()==2:
            data['last'] += 1
            assert all(q[bad|j]==j for j in bits((2*z-1)^bad))
            base = expand(bad|z)
            i = p & large[base]
            assert i and not i & ~high
            fixed = [out for x,out in large.items() if x & base == base]
            assert len(set(fixed)) == 1<<(m-4)
            assert all(not i & ~out for out in fixed)
    fresh = anypair and not good and not hits
    data['fresh'] += fresh
    return fresh

def designed(m, rng):
    v = (1<<m)-1
    wins = {a:rng.choice(bits(a)) for a in sets(v,4) if a&3 == 3}
    for p in sets(v^3,3):
        i = rng.choice(bits(p))
        r = rng.choice([1,2])
        wins[p|r] = i
        wins[p|(3^r)] = rng.choice(bits(p|(3^r)))
        for j in bits(v^p^3):
            wins[p|j] = wins.get(p|j,0) | i
    return table(v,wins)

if __name__ == '__main__':
    assert __debug__
    rng = Random(142203)
    shown = False
    for m in range(4,10):
        v = (1<<m)-1
        data = Counter()
        for t in sets(v,3):
            check(m,{a:a & ~t if a.bit_count()>=4 else 0 for a in range(v+1)},data)
        if m == 4:
            for b in range(1,16):
                check(m,{x:b if x==v else 0 for x in range(v+1)},data)
        if m == 5:
            four = sets(v,4)
            for choice in product(*map(bits,four)):
                check(m,table(v,dict(zip(four,choice,strict=True))),data)
        if m >= 6:
            for _ in range(48):
                h = designed(m,rng)
                if check(m,h,data) and not shown and h[v]==v and m>=7:
                    print('extra example',m,[(a,h[a]) for a in sorted(sets(v,4))])
                    shown = True
        print(m,dict(data),flush=True)
    assert shown
