"""Exact check of the six-label exception in A033, using only Python's standard library."""
from itertools import combinations, permutations
from math import prod


def bits(x):
    return [1 << i for i in range(x.bit_length()) if (1 << i) & x]


def exceptional(m):
    """Branch on every triple winner. Prune only when a good triple is certain."""
    v = (1 << m)-1
    triples = [t for t in range(v+1) if t.bit_count() == 3]
    # The block of m bits starting at m*A records which outside labels
    # have already won a triple contained in A plus that label.
    flags, targets = {}, {}
    for t in triples:
        for x in bits(t):
            affected = [a for a in triples if t & ~a == x]
            flags[t, x] = sum(x << (m*a) for a in affected)
            targets[t, x] = [(v ^ a) << (m*a) for a in affected]

    leaves, visited = set(), 0
    row = {}

    def visit(i, won):
        nonlocal visited
        visited += 1
        if i == len(triples):
            leaves.add(tuple(row.items()))
            return
        t = triples[i]
        for x in bits(t):
            updated = won | flags[t, x]
            if any(updated & mask == mask for mask in targets[t, x]):
                continue
            row[t] = x
            visit(i+1, updated)
            del row[t]

    visit(0, 0)
    print(f"{m} labels. {prod(t.bit_count() for t in triples)} choices, "
          f"{visited} visited nodes, {len(leaves)} exceptional.")
    return leaves


# Increasing triple masks. The associated integer is the winning bit.
REP = ((7, 1), (11, 1), (13, 4), (14, 2), (19, 1), (21, 4), (22, 2),
       (25, 8), (26, 8), (28, 8), (35, 1), (37, 4), (38, 2), (41, 32),
       (42, 32), (44, 32), (49, 16), (50, 16), (52, 16), (56, 8))
PACK = (0, 7, 27, 29, 30, 43, 45, 46, 51, 53, 54, 56, 31, 47, 55, 59, 61, 62, 63)


def permuted(p):
    def image(x):
        return sum(1 << p[j] for j in range(6) if x & (1 << j))
    return tuple(sorted((image(t), image(w)) for t, w in REP))


def check():
    assert not exceptional(4)
    assert not exceptional(5)
    exceptions = exceptional(6)
    orbit = {permuted(p) for p in permutations(range(6))}
    assert exceptions == orbit and len(orbit) == 360
    # Check every surviving table independently, without the branch masks.
    triples = {x for x in range(64) if x.bit_count() == 3}
    for table in orbit:
        assert len(table) == len(triples) and {t for t, x in table} == triples
        assert all(x in bits(t) for t, x in table)
        for a in triples:
            assert any(all(w != x or t | a != a | x for t, w in table)
                       for x in bits(63 ^ a))

    # Build the actual intervals as sets of points. A lower bound suffices.
    assert len(set(PACK)) == len(PACK) == 19
    rows = []
    for x in PACK:
        winners = {w for t, w in REP if t | x == x}
        row = {y for y in range(64) if y | x == x and all(y & w for w in winners)}
        assert x in row
        rows.append(row)
    assert all(a.isdisjoint(b) for a, b in combinations(rows, 2))
    print("One orbit on six labels. The displayed 19 intervals are pairwise disjoint.")


if __name__ == "__main__":
    check()
