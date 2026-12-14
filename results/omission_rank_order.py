"""Direct checks of ordering, essential deletions and variable-depth trees."""

from functools import cache
from itertools import product
from chain_control import contractions


def bits(x):
    while x:
        b = x & -x
        yield b
        x -= b


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y - 1) & x


def test(h, order):
    """The stronger and weaker conditions of the note, on every input."""
    unique = True
    later = {i: sum(order[j+1:]) for j, i in enumerate(order)}
    for x, y in enumerate(h):
        if y.bit_count() < 3:
            continue  # At most one other survivor.
        for p in bits(y):
            b = sum(i for i in bits(later[p] & y) if not h[x ^ i] & p)
            if b.bit_count() < 2:
                continue
            unique = False
            if all(h[x ^ z] & (b | p) for z in bits(x)):
                return False, False
    return unique, True


def capacity(h):
    return [max(y.bit_count() for y in subsets(x) if not h[y])
            for x in range(len(h))]


def scan(h, order, rho):
    """Check the leaf condition, the reset and both sides of the first label."""
    top = len(h) - 1
    d = rho[top]
    k = len(order) - d
    rows = set()

    def visit(j, yes, no, recorded=False):
        x = top ^ no
        assert not yes & ~h[x]
        if not recorded and (yes | no).bit_count() == k:
            recorded = True
            y = h[x] if x.bit_count() > d else 0
            assert not yes & ~y and not y & no and y not in rows
            rows.add(y)
        if j == len(order):
            assert recorded and len(order) - (yes | no).bit_count() <= rho[x]
            return
        i = order[j]
        if h[x] & i and not yes & ~h[x ^ i]:
            visit(j+1, yes, no | i, recorded)
            visit(j+1, yes | i, no, recorded)
        else:
            visit(j+1, yes, no, recorded)

    visit(0, 0, 0)
    assert len(rows) == 1 << k
    if k:
        i = next(i for i in order if h[top] & i)
        assert 2 * sum(bool(y & i) for y in rows) == len(rows)


def possible(h, rho):
    """Independent existential tree test. Try stopping, then all legal splits."""
    @cache
    def valid(x, yes):
        if yes & ~h[x]:
            return False
        if (x ^ yes).bit_count() <= rho[x]:
            return True
        return any(valid(x ^ i, yes) and valid(x, yes | i)
                   for i in bits(x ^ yes))

    result = valid(len(h)-1, 0)
    valid.cache_clear()
    return result


def small(m):
    order = tuple(bits((1 << m)-1))
    total = weak = strong = two = 0
    for h in contractions(m):
        total += 1
        rho = capacity(h)
        assert rho[-1] == max((x ^ y).bit_count() for x, y in enumerate(h))
        unique, common = test(h, order)
        if common:
            strong += unique
            weak += 1
            scan(h, order, rho)
        if rho[-1] <= 2:
            two += 1
            assert possible(h, rho)
    print(f"m={m} total={total} unique={strong} common={weak} two-loss trees={two}")


def build(m, rules):
    h = []
    rules = list(rules)
    for x in range(1 << m):
        y = 0
        for t, p in rules:
            assert t & p == p
            if t & x == t:
                y |= p
        h.append(y)
    return h


def arcs(m, r):
    order = tuple(bits((1 << m)-1))
    h = build(m, [(sum(order[(i+j) % m] for j in range(r)), p)
                  for i, p in enumerate(order)])
    rho = capacity(h)
    assert rho[-1] == m - (m+r-1)//r
    assert test(h, order) == (False, True)
    scan(h, order, rho)

def blocks():
    # All 81 triple winners on a four-label first block A. A directed
    # three-cycle on the second block may also be activated by A.
    order = [16, 32, 64]
    edges = [(48, 32), (96, 64), (80, 16)]
    triples = [7, 11, 13, 14]
    checks = {}
    for w in product(*(bits(t) for t in triples)):
        internal = list(zip(triples, w, strict=True))
        for switches in ([], [(19, 16)], [(i | j, j) for i, j in zip((1, 2, 4), order)],
                         [(23, 16), (47, 32), (75, 64)]):
            h = build(7, internal + edges + switches)
            rho = capacity(h)
            assert possible(h, rho)
            checks[rho[-1]] = checks.get(rho[-1], 0) + 1
    print("Ordered block trees by actual loss", sorted(checks.items()))


def main():
    for m in range(1, 5):
        small(m)
    for m in range(4, 10):
        for r in range(3, m):
            arcs(m, r)
    print("All 21 cyclic length tests, 4 to 9 labels")
    blocks()
    print("PASS")


if __name__ == "__main__":
    assert __debug__
    main()
