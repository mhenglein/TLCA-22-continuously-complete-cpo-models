"""A040. Exhaustion of the graph test on projections of one seven-bit image."""
from itertools import combinations


def bits(x):
    return [b for b in (1, 2, 4, 8, 16, 32, 64) if x & b]


def rotate(x):
    return ((x << 1) & 127) | (x >> 6)


def make_table():
    # A single chosen bit per triple. Complete the five orbits by rotation.
    win = {}
    for triple, bit in ((7, 2), (11, 1), (13, 8), (19, 1), (21, 16)):
        for _ in range(7):
            assert triple not in win and bit in bits(triple)
            win[triple] = bit
            triple, bit = rotate(triple), rotate(bit)
    assert set(win) == {x for x in range(128) if x.bit_count() == 3}
    h = []
    for x in range(128):
        y = 0
        for triple in combinations(bits(x), 3):
            y |= win[sum(triple)]
        h.append(y)
    for x, y in enumerate(h):
        assert y & ~x == 0 and h[rotate(x)] == rotate(y)
        assert (x ^ y).bit_count() <= 2
        assert all(not y & ~h[z] for z in range(128) if x & ~z == 0)
    return h


def fit(image, u):
    # Test rank 5 on u. For |u| > 5 it suffices to try loopless graphs.
    rows = sorted({y & u for y in image})
    d = u.bit_count()-5
    assert d >= 0
    if d == 0:
        return len(rows) == 32, 0
    labels = bits(u)
    tests = []
    for x in range(128):
        if x & ~u == 0 and x.bit_count() > d:
            tests.append((x, [y for y in rows if y & ~x == 0]))
    nodes = 0

    def search(arcs):
        nonlocal nodes
        nodes += 1
        uncovered = None
        for x, possible in tests:
            live = 0
            for i, j in arcs:
                if x & i and x & j:
                    live |= j
            # More arcs can only increase the required set of bits.
            if not any(live & ~y == 0 for y in possible):
                return False
            if uncovered is None and x.bit_count() == d+1 and not live:
                uncovered = x
        if uncovered is None:
            return True
        # Every completion contains at least one directed edge here.
        for i in labels:
            for j in labels:
                if i != j and uncovered & i and uncovered & j:
                    if search(arcs + [(i, j)]):
                        return True
        return False

    return search([]), nodes


def check():
    table = make_table()
    rows = set(table)
    assert len(rows) == 65 and 0 in rows
    assert all(sum(bool(y & i) for y in rows) == 35 for i in bits(127))
    assert len({y & 120 for y in rows}) == 16
    print("Seven labels, 35 triple winners, 65 outputs. Each bit occurs 35 times.")
    print("Mask 120 shattered. Testing graph rank five.")
    for n in (5, 6, 7):
        counts = [fit(rows, sum(t)) for t in combinations(bits(127), n)]
        assert not any(ok for ok, _ in counts)
        print(f"Size {n}. {len(counts)} projections, {sum(c for _, c in counts)} "
              "search nodes, no solution.")
    a, b = 3, 12
    guard = [((x & a) if x & b else 0) | (4 if x & b == b else 0)
             for x in range(16)]
    assert max((x ^ y).bit_count() for x, y in enumerate(guard)) == 2
    assert [x for x in range(16) if x.bit_count() == 2 and not guard[x]] == [a]
    assert {guard[x] for x in range(16) if x & a == a} == {0, 3, 7}
    print("Two-label requirement. Unique largest empty input 3, three guarded outputs.")


if __name__ == "__main__":
    check()
