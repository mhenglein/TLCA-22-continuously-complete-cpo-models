"""A040. Check the local common-row conclusion directly. Python 3.11+."""
from itertools import combinations
from random import Random


def bits(x):
    while x:
        i = x & -x
        yield i
        x -= i


def masks(x, size):
    return [sum(t) for t in combinations(bits(x), size)]


def check(h, d, u):
    v = len(h) - 1
    n = v.bit_count() - d - 1
    assert u.bit_count() == d + 1
    rows = set()
    local_outside = distant_inside = False
    for x, y in enumerate(h):
        assert not y & ~x and (x ^ y).bit_count() <= d
        assert all(not h[x ^ i] & ~y for i in bits(x))
        if x.bit_count() <= d:
            assert not y
            continue
        rows.add(y)
        if x.bit_count() == d + 1 and y.bit_count() < d - 1:
            if (x & ~u).bit_count() <= 3:
                assert y & ~u
                local_outside = True
            elif not y & ~u:
                distant_inside = True
    minimal = [y for y in rows if not y & ~u and
               not any(z != y and not z & ~y for z in rows)]
    values = {r: sum(not r & ~y for y in rows) for r in minimal}
    assert max(values.values()) >= 1 << n
    return values, local_outside, distant_inside


def structured(k, d):
    # The bits 1,2,4,8,16 stand for a,b,c,f,r. Fix all but r in R
    # to survive whenever selected at a large input.
    core = ((1 << (d - 2)) - 1) << 5
    r = core | 16
    u = r | 3
    v = (1 << (k + d)) - 1
    near = (u ^ 3) | 12
    far = (u ^ sum(list(bits(u ^ 1))[:4])) | sum(list(bits(v ^ u))[:4])
    assert far & 1 and far & 4
    h = []
    for x in range(v + 1):
        y = x & ~31
        for i, j in [(1, 4), (1, 8), (2, 4), (2, 8), (4, 8)]:
            if x & i and x & j:
                y |= i
        if x & 19 == 19:
            y |= 16
        if x.bit_count() <= d:
            y = 0
        h.append(y)
    before, a, b = check(h, d, u)
    assert all(x.bit_count() >= d - 1 for x in h if x)
    assert not a and not b and before[r] == 3 << (k - 3)
    assert h[near] & 4 and h[far] & 1
    h[near] = 4
    h[far] = 1
    after, a, b = check(h, d, u)
    assert a and b and after[r] == before[r]
    return min(after.values()), max(after.values())


def samples(rng, k, d):
    v = (1 << (k + d)) - 1
    u = (1 << (d + 1)) - 1
    h = [0] * (v + 1)
    for t in masks(v, d + 1):
        low = list(bits(t & ~u))
        if (t & ~u).bit_count() > 3:
            h[t] = rng.choice(list(bits(t)))
        elif low and rng.randrange(2):
            h[t] = rng.choice(low)
        else:
            h[t] = sum(rng.sample(list(bits(t)), d - 1))
    for x in range(v + 1):
        if x.bit_count() >= d + 2:
            for i in bits(x):
                h[x] |= h[x ^ i]
            if rng.randrange(6) == 0:
                h[x] |= rng.choice(list(bits(x)))
    return check(h, d, u)


if __name__ == '__main__':
    for k in range(5, 9):
        print("k", k, "d=4..6, local min and max", [structured(k, d) for d in range(4, 7)])
    rng = Random(174486)
    count = inside = outside = 0
    for k in range(5, 8):
        for d in range(3, 6):
            for _ in range(32):
                vals, a, b = samples(rng, k, d)
                count += 1
                inside += b
                outside += a
    print("samples", count, "small distant inside", inside, "small nearby outside", outside)
