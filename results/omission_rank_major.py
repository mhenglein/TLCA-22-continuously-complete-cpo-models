"""Direct comparisons of ordered and actual fibre masses in A040."""
from collections import Counter
from functools import cache
from itertools import accumulate, product

from chain_control import contractions


def ordered(x, d):
    for _ in range(d):
        x &= x-1
    return x


def sums(h):
    return list(accumulate(sorted(Counter(h).values(), reverse=True)))


@cache
def bounds(m, d):
    return sums([ordered(x, d) for x in range(1 << m)])


def masses(h, a, b):
    # Input probability a/(a+b), scaled to the common denominator (a+b)^m.
    m = len(h).bit_length()-1
    mu = [a**x.bit_count()*b**(m-x.bit_count()) for x in range(len(h))]
    nu = [0]*len(h)
    for x, y in enumerate(h):
        nu[y] += mu[x]
    assert sum(mu) == sum(nu) == (a+b)**m
    return mu, nu


def weighted(h, equal=False):
    m = len(h).bit_length()-1
    for a, b in ((1, 1), (3, 2), (2, 1), (3, 1)):
        mu, nu = masses(h, a, b)
        assert all(b*v <= (b+a*m)*u for u, v in zip(mu, nu, strict=True))
        for s in range(1, m+1):
            actual = sum(max(0, b*v-a*s*u) for u, v in zip(mu, nu, strict=True))
            bound = b**(s+1)*(a+b)**(m-s)
            assert actual <= bound and (not equal or actual == bound)


def check(h):
    m = len(h).bit_length()-1
    d = max((x ^ y).bit_count() for x, y in enumerate(h))
    limit = bounds(m, d)
    top = sums(h)
    assert len(top) >= len(limit)
    assert all(x <= y for x, y in zip(top, limit))
    if d <= 1:
        weighted(h)
    return d


def winners(m, d):
    edges = [x for x in range(1 << m) if x.bit_count() == d+1]
    choices = [[1 << i for i in range(m) if e >> i & 1] for e in edges]
    supersets = [[x for x in range(1 << m) if not e & ~x] for e in edges]
    for w in product(*choices):
        h = [0]*(1 << m)
        for bit, xs in zip(w, supersets, strict=True):
            for x in xs:
                h[x] |= bit
        yield h


def main():
    for m in range(1, 6):
        weighted([ordered(x, 1) for x in range(1 << m)], equal=True)
    for m in range(1, 5):
        counts = Counter(check(h) for h in contractions(m))
        assert sum(counts.values()) == (2, 9, 216, 160000)[m-1]
        print("All maps", m, "loss counts", sorted(counts.items()))
    for d in range(1, 5):
        counts = Counter(check(h) for h in winners(5, d))
        assert counts == {d: (1024, 59049, 1024, 5)[d-1]}
        print("Single winners", 5, "loss counts", sorted(counts.items()))
    # Weight p=1/3 fails at loss one on a two-element gate.
    mu, nu = masses([0, 0, 0, 3], 1, 2)
    assert sum(u for u, v in zip(mu, nu, strict=True) if v) == 5 < 6
    # Loss two. On three bits, the full set chooses bit 1.
    h = [0]*7 + [1]
    c = {x: {i for i in (1, 2, 4) if not i & x and not i & h[x | i]}
         for x in range(8)}
    down = {x for x in c if len(c[x]) >= 2}
    assert down == {0, 1, 2, 4}
    assert 3 not in down and 2 in c[1] and 1 in c[2]
    print("Below-half weight and overlapping cubes at two losses verified.")


if __name__ == "__main__":
    main()
