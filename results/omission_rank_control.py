"""Exact finite controls for A040. Python 3.11+, standard library only."""
from itertools import combinations
from math import comb


def bits(n):
    return tuple(1 << i for i in range(n))


def check(table, d):
    labels = bits((len(table) - 1).bit_length())
    assert len(table) == 1 << len(labels)
    assert max((x ^ y).bit_count() for x, y in enumerate(table)) == d
    assert all(x & y == y and all(y & ~table[x | i] == 0 for i in labels)
               for x, y in enumerate(table))
    return len(set(table))


def restricted(table, w):
    return len({y for x, y in enumerate(table) if not x & w})


def small():
    # The two thresholds use the number present in the opposite group.
    a, b = 31, 31 << 5
    h = [((x & a) if (x & b).bit_count() >= 4 else 0) |
         ((x & b) if (x & a).bit_count() >= 4 else 0) for x in range(1024)]
    assert check(h, 6) == 87
    assert all(restricted(h, i) == 46 for i in bits(10))
    assert all(sum(bool(y & i) for y in set(h)) == 41 for i in bits(10))
    print("Thresholds. All 1024 inputs, 87 outputs, 46 after each deletion, target 16.")


# Tables by the four-bit input in order. Opposite labels form the two pairs.
LOW = (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 8, 0, 4, 2, 15)
HIGH = tuple((5 if x & 5 == 5 else 0) | (10 if x & 10 == 10 else 0)
             for x in range(16))


def contraction(r, b):
    assert r % 2 == 0
    for x in range(1 << (2*r)):
        if x.bit_count() <= r:
            yield 0
            continue
        full_pairs = sum((x >> j & 5) == 5 for j in range(0, 2*r, 4))
        full_pairs += sum((x >> j & 10) == 10 for j in range(0, 2*r, 4))
        row = LOW if full_pairs <= b else HIGH
        yield sum(row[(x >> j) & 15] << j for j in range(0, 2*r, 4))


def small_count(r, b):
    # Count by numbers of nonempty blocks and of full blocks.
    return sum(comb(r//2, j) * comb(j, f) * 4**(j-f)
               for j in range(1, min(r//2, b)+1) for f in range(min(j, b-j)+1))


def coefficients(r, b):
    # Differentiate (1+4z+z²)^(r/2) to get a linear-time recurrence.
    prev, now, total = 0, 1, 0
    for j in range(b):
        nxt, rem = divmod(4*(r//2-j)*now + (r-j+1)*prev, j+1)
        assert rem == 0
        total += nxt
        prev, now = now, nxt
    return total


def binom_sum(n, j):
    total = value = 1
    for i in range(1, j+1):
        value = value*(n+1-i)//i
        total += value
    return total


def pairs():
    assert all(x & y == x for x, y in zip(LOW, HIGH, strict=True))
    assert check(LOW, 2) == 6
    assert check(HIGH, 2) == 4
    for r in (2, 4, 6, 8):
        previous = None
        for b in range(1, r+1):
            h = list(contraction(r, b))
            n = check(h, r)
            assert small_count(r, b) == coefficients(r, b)
            assert n == 1 + 2**r - binom_sum(r, b) + small_count(r, b)
            if previous:
                assert all(x & y == y for x, y in zip(previous, h, strict=True))
            previous = h
            # Test freeness independently using the definition on C.
            full = len(h)-1
            for g in range(min(b, r//2)):
                for f in combinations(bits(2*r), r-g):
                    assert any(not h[full ^ (sum(f)-i)] & i for i in f)
        print("Pairs. Rank", r, "all", r, "switches, all inputs, edges and free-set tests pass.")


def switched():
    # Small instance before the boundary lift. This tests the direction of the
    # switch, order, the full extended value and the two types of input witness.
    r, s = 6, 3
    a, b = 1, 2
    old = [list(contraction(r, j)) for j in (a, b)]
    q = [len(set(row)) for row in old]
    assert q[0] < q[1]
    k = r+s
    m = 2*r+s
    mask = (1 << (2*r))-1
    def value(x, reverse=False):
        part = x >> (2*r)
        branch = (s-part.bit_count() >= (s+1)//2) ^ reverse
        return 0 if x.bit_count() <= m-k else old[branch][x & mask] | (part << (2*r))
    h = [value(x) for x in range(1 << m)]
    n = check(h, m-k)
    assert n == sum(q[s-x.bit_count() >= (s+1)//2] for x in range(1 << s))
    counts = [restricted(h, i) for i in bits(m)]
    # This toy instance only tests strict improvement on the new labels.
    assert all(2*c > n for c in counts[-s:])
    assert all(2*c == n for c in counts[:2*r])
    assert any(value(x, True) & ~value(x | i, True)
               for x in range(1 << m) for i in bits(m))
    print("Small switch without lift. Counts", q, "combined", n,
          "after an old or new deletion", counts[0], counts[-1], "reverse switch fails.")


def simultaneous():
    # Direct 17-label control without C030. The bit at position 16 is new.
    flag = 1 << 16
    h = list(contraction(8, 2))
    h.extend((y | flag) if x.bit_count() >= 8 else 0
             for x, y in enumerate(contraction(8, 1)))
    assert check(h, 8) == 600
    rows = []
    for size in (1, 2):
        counts = {restricted(h, sum(w)) for w in combinations(bits(17), size)}
        assert min(counts) * 2**size > 600
        rows.append(sorted(counts))
    assert rows == [[310, 336], [156, 176, 284]]
    print("17 labels. All 131072 inputs, 600 outputs. Retained after one or two deletions", rows)


def constants():
    # Entropy bounds as exact integer comparisons after clearing exponents.
    # H_2(23/50)/2 + 23/50 > 95/100.
    assert 50**50 > (23**23 * 27**27) * 2**49
    # log2(46/25)/2 + (23/100)log2(5) < 98/100.
    assert 46**50 * 5**23 < 25**50 * 2**98
    assert 100**100 < 2**80 * 23**23 * 77**77
    assert 100 * (256-1-118) > 53 * (256-1)
    for t in (1, 3, 16):
        # Count comparisons alone, independent of the asymptotic g+1 condition.
        r = 512*t
        b = 23*r//100
        l = coefficients(r, b)
        assert 2**(95*r) < l**100 < 2**(98*r)
        assert binom_sum(r, b)**5 < 2**(4*r)
        assert coefficients(r, t)**10 < 2**r
        assert 2**t * binom_sum(r, b) + 2**(480*t) + 1 < l//32
    print("Exact exponential comparisons and count checks at t = 1, 3, 16 pass.")


if __name__ == "__main__":
    small()
    pairs()
    switched()
    simultaneous()
    constants()
