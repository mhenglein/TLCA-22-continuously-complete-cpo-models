"""Direct tests of the compression and restricted counts in A040."""

from chain_control import contractions


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x-1) & mask
    yield 0


def restricted(h, d):
    empty = [x for x, y in enumerate(h) if not y and x.bit_count() == d]
    values = {y for x, y in enumerate(h) if any(x & p == p for p in empty)}
    return empty, len(values), len(set(h))


def lawful(h, d):
    for x, y in enumerate(h):
        assert set(subsets(x)) == {z for z in range(len(h)) if not z & ~x}
        assert not y & ~x and (x ^ y).bit_count() <= d
        assert all(not h[z] & ~y for z in subsets(x))


def witnesses():
    disjoint = [
        0,0,0,0,0,1,2,3,0,1,2,3,0,13,14,15,
        0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
        0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
        32,33,34,35,52,53,54,55,40,41,42,43,60,61,62,63,
    ]
    adjacent = [
        0,0,0,0,0,0,4,5,0,1,2,3,4,5,6,7,
        0,1,2,3,4,5,6,7,16,17,18,19,28,29,30,31,
    ]
    for h, expected in ((disjoint, ([3,12],15,32)), (adjacent, ([3,5],7,16))):
        lawful(h, 2)
        assert restricted(h, 2) == expected
        print("Empty pairs, restricted and total counts", expected)


def interior(h, m, s):
    top = (1 << m)-1
    c = [top ^ h[top ^ x] for x in range(top+1)]
    small = [x for x in range(top+1) if x.bit_count() <= s]
    assert all(c[x] != top for x in small)
    old = len({c[x] for x in small if x.bit_count() < s})
    single = {c[1 << i]: 1 << i for i in range(m)}
    w = sum(bit for a, bit in single.items()
            if not any(a != b and a & b == a for b in single))
    r = w.bit_count()
    result = {}
    for x in subsets(w):
        if x.bit_count() <= s:
            y = sum(bit for bit in single.values() if bit & w and not c[bit] & ~c[x])
            assert not x & ~y and y != w
            result[x] = y
    new = len({y for x, y in result.items() if x.bit_count() < s})
    assert s+1 <= r < new <= old, (s,r,new,old,h,c,single,w,result)
    assert new + r >= (2 << s)-1 and new >= 1 << s
    if s >= 3:
        assert new >= r + (1 << (s-1))


def check():
    for m in range(1, 5):
        interior_count = restricted_count = 0
        for h in contractions(m):
            d = max((x ^ y).bit_count() for x, y in enumerate(h))
            if d:
                empty, count, _ = restricted(h, d)
                assert empty and (count << (2*d)) >= 2 << m
                restricted_count += 1
            for s in range(2, m-d):
                interior(h, m, s)
                interior_count += 1
        print("Labels", m, "restricted tests", restricted_count, "compressions", interior_count)


if __name__ == "__main__":
    witnesses()
    check()
