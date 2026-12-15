"""Integer checks for notes/2026-12-15-a040-ordered.md, Python 3.11+."""

from itertools import product


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def subsets(mask):
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & mask


def valid(h):
    return all(not w & ~x and all(not h[x ^ i] & ~w for i in bits(x))
               for x, w in enumerate(h))


def reset(h, t):
    return tuple(w if x.bit_count() > t else 0 for x, w in enumerate(h))


def dimension(h):
    a = len(h).bit_length() - 1
    assert 1 << a == len(h)
    return a


def heights(h):
    # Direct subset enumeration, used on the small examples.
    z = {}
    for x, w in enumerate(h):
        rho = max(y.bit_count() for y in subsets(x) if not h[y])
        z[w] = max(z.get(w, 0), rho)
    return z


def profile(h):
    # All thresholds from the original fibres, via a recurrence for rho.
    rho = []
    size = {}
    z = {}
    for x, w in enumerate(h):
        rho.append(max(rho[x ^ i] for i in bits(x)) if w else x.bit_count())
        size[w] = max(size.get(w, 0), x.bit_count())
        z[w] = max(z.get(w, 0), rho[x])
    return tuple(sum(1 << max(t, z[w]) for w in z if not w or size[w] > t)
                 for t in range(dimension(h) + 1))


def maps(n):
    # Assign outputs in increasing mask order, directly imposing all lower bounds.
    table = [0] * (1 << n)

    def extend(x):
        if x == len(table):
            yield tuple(table)
            return
        required = 0
        for i in bits(x):
            required |= table[x ^ i]
        for extra in subsets(x ^ required):
            table[x] = required | extra
            yield from extend(x + 1)

    yield from extend(0)


def auxiliary(h, z, r):
    a = dimension(h)
    d = z[0]
    rho = [max(y.bit_count() for y in subsets(x) if not h[y]) for x in range(1 << a)]
    full = []
    for y in range(1 << (d - r)):
        for x, w in enumerate(h):
            prefix = (1 << max(0, rho[x] - r)) - 1
            full.append(w | ((prefix & y) << a))
    assert valid(full)
    assert max((x ^ w).bit_count() for x, w in enumerate(full)) <= d
    assert (len(set(full)) << r) == sum(1 << v for v in z.values())


def compress(mask, selected):
    return sum(1 << j for j, i in enumerate(bits(selected)) if i & mask)


def check_splits(h):
    v = len(h) - 1
    scores = profile(h)
    hits = strict = 0
    for a in range(1, v):
        b = v ^ a
        xs = sorted(subsets(a))
        ys = sorted(subsets(b))
        if any((h[x | y] ^ h[x]) & a for x in xs for y in ys):
            continue
        g = profile(tuple(compress(h[x], a) for x in xs))
        k = [profile(tuple(compress(h[x | y], b) for y in ys)) for x in xs]
        lower = min(min(row) for row in k)
        for t, w in enumerate(scores):
            rhs = g[max(0, t - b.bit_count())] * lower
            assert w >= rhs
            hits += 1
            strict += w > rhs
    return hits, strict


def small():
    cases = tests = lifts = identities = splits = strict = 0
    for a in range(1, 4):
        count = 0
        for h in maps(a):
            assert valid(h)
            count += 1
            cases += 1
            for t, w in enumerate(profile(h)):
                tests += 1
                f = reset(h, t)
                z = heights(f)
                assert w == sum(1 << v for v in z.values())
                assert w >= len(f)
                for r in range(min(z.values()) + 1):
                    auxiliary(f, z, r)
                    lifts += 1
                if t <= heights(h)[0]:
                    on_layer = {v for x, v in enumerate(h) if x.bit_count() >= t}
                    assert 0 in on_layer
                else:
                    # Test also the replacement of the missing empty row.
                    assert (len({v for x, v in enumerate(h) if x.bit_count() >= t})
                            << t) >= min(profile(h))
                for i in bits(len(f) - 1):
                    if f[i] != i:
                        continue
                    sub = sorted(subsets((len(f) - 1) ^ i))
                    total = sum(profile(tuple(compress(f[x | b], (len(f) - 1) ^ i)
                                              for x in sub))[0] for b in (0, i))
                    assert total <= w
                    identities += 1
            n, extra = check_splits(h)
            splits += n
            strict += extra
        assert count == (2, 9, 216)[a - 1]
    print(f"Maps on 1..3 labels = {cases}, thresholds = {tests}, auxiliary maps = {lifts}")
    print(f"Identity splits = {identities}, ordered split thresholds = {splits}, strict = {strict}")


def fano(x):
    return sum(1 << i for i in range(7)
               if all(x & (1 << ((i + j) % 7)) for j in (0, 1, 3)))


def vc(image, n):
    return max(x.bit_count() for x in range(1 << n)
               if len({w & x for w in image}) == 1 << x.bit_count())


def adaptive():
    line = 11
    f = tuple(fano(x) for x in range(128))
    weak = tuple(0 if x == line else w for x, w in enumerate(f))
    for table in (f, weak):
        assert valid(table) and min(profile(table)) >= 128
        assert max(x.bit_count() for x, w in enumerate(table) if not w) == 4
        # No first label satisfies the common-essential-label test at the full input.
        essential = {i: sum(j for j in bits(127) if not table[127 ^ j] & i)
                     for i in bits(127)}
        for i in bits(127):
            meet = 127
            for j in bits(essential[i]):
                meet &= essential[j]
            assert not meet
    assert vc(set(f) | set(weak), 7) == 3
    h = []
    for c, y, x in product(range(2), range(128), range(128)):
        first = f[x] if c and y & 1 else weak[x]
        second = f[y] if c or x & 1 else weak[y]
        h.append(first | (second << 7) | (c << 14))
    assert valid(h)
    assert max(x.bit_count() for x, w in enumerate(h) if not w) == 8
    assert min(profile(h)) >= 1 << 15
    # Compute transitive closure of actual one-bit influences.
    reach = {i: i for i in bits(32767)}
    for x, w in enumerate(h):
        for i in bits(x):
            reach[i] |= w ^ h[x ^ i]
    for i in reach:
        for j in reach:
            if reach[j] & i:
                reach[j] |= reach[i]
    assert all(reach[i] == 16383 for i in bits(16383)) and reach[16384] == 32767
    print("Adaptive map, m=15 d=8, largest static component = 14")
    print(f"Unreset values = {len(set(h))}, reset values = {len(set(reset(h, 8)))}")
    print(f"Weighted counts through thresholds 0..15 = {profile(h)}")
    pent = {sum(1 << i for i in range(5) if x & (1 << i) and
                any(x & (1 << ((i + j) % 5)) for j in (1, 3))) for x in range(32)}
    assert vc(pent, 5) == 3
    print("Shattered size bounds, each seven-label block = 3, pentagon = 3")


if __name__ == "__main__":
    assert __debug__, "run with assertions enabled"
    small()
    adaptive()
