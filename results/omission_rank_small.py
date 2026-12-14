"""Direct controls for the core estimate and its trace counts. Python 3.11+."""
from fractions import Fraction
from itertools import product
from math import prod

from chain_control import contractions


def bits(x):
    return [1 << j for j in range(x.bit_length()) if (x >> j) & 1]


def subsets(x):
    return [a for a in range(x+1) if not a & ~x]


def small(m):
    v = (1 << m)-1
    sub = list(map(subsets, range(v+1)))
    outside = [bits(v ^ x) for x in range(v+1)]
    maps = cores = traces = cones = 0
    for h in contractions(m):
        maps += 1
        d = max((x ^ y).bit_count() for x, y in enumerate(h))
        for s in range(v+1):
            if any(2*sum(bool(h[x | i] & i) for x in sub[s]) < len(sub[s])
                   for i in outside[s]):
                continue
            cores += 1
            for z in sub[v ^ s]:
                traces += 1
                eligible = [x for x in sub[s] if h[x | z] & z == z]
                for p in sub[s]:
                    if h[p | z] & s:
                        continue
                    cones += 1
                    size = sum(p & x == p for x in eligible)
                    assert size << d >= len(sub[s])
                images = {h[x | z] for x in eligible}
                assert all(y & ~s == z for y in images)
                assert len(images) << d >= len(sub[s])
    print('m', m, 'maps, cores, traces, cones', maps, cores, traces, cones)


def steps():
    # Verify the random-step drift by summing over all choices of new labels.
    # Include both saturated and unsaturated probabilities.
    tests = unsat = mixed = equality = 0
    for n in (6, 7, 8):
        v = (1 << n) - 1
        b = bits(v)
        choices = [sum(1 << ((j+r) % n) for r in range(1, (n+1)//2))
                   for j in range(n)]
        if n % 2 == 0:
            for j in range(n//2):
                choices[j] |= 1 << (j+n//2)
        for direction in (choices, [i-1 for i in b]):
            h = [sum(i for i, z in zip(b, direction) if i & x and z & x)
                 for x in range(v+1)]
            assert max((x ^ y).bit_count() for x, y in enumerate(h)) == 1
            sub = list(map(subsets, range(v+1)))
            a = [{i:Fraction(sum(not h[x | i] & i for x in sub[s]), len(sub[s]))
                  for i in bits(v ^ s)} for s in range(v+1)]
            w = [sum(t.values()) for t in a]
            for s in range(v+1):
                if not w[s]:
                    continue
                q = {i:min(Fraction(1), 4*z/w[s]) for i,z in a[s].items()}
                dist = {t:prod(p if i & t else 1-p for i,p in q.items())
                        for t in sub[v ^ s]}
                assert sum(dist.values()) == 1
                assert sum(t.bit_count()*p for t,p in dist.items()) <= 4
                new = sum(p*w[s | t] for t,p in dist.items())
                assert 2*new <= w[s]
                tests += 1
                unsat += any(0 < p < 1 for p in q.values())
                mixed += (max(q.values()) == 1 and any(0 < p < 1 for p in q.values()))
                equality += 2*new == w[s]
    print('steps, some unsaturated, mixed, tight', tests, unsat, mixed, equality)
    assert unsat and mixed


if __name__ == '__main__':
    assert __debug__
    for m in range(1, 5):
        small(m)
    steps()
