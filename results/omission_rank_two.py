"""Direct controls for the loss-two dichotomy. Bits encode subsets."""
from collections import Counter
from functools import cache
from itertools import combinations

from chain_control import contractions


def bits(n):
    return [1 << i for i in range(n)]


@cache
def upsets(n):
    cube = range(1 << n)
    labels = bits(n)
    return [frozenset(x for x in cube if mask >> x & 1) for mask in range(1 << len(cube))
            if all(mask >> (x | i) & 1 for x in cube if mask >> x & 1 for i in labels)]


@cache
def guards(n, singles, pairs):
    labels = bits(n)
    out = [g for g in upsets(n) if pairs <= g
           and any(a | b in g and all(i | a in g or i | b in g for i in singles)
                   for a in labels for b in labels)]
    # The tested outputs on minimal families are present on every larger one.
    return [g for g in out if not any(h < g for h in out)], len(out)


def repair(h, beats):
    full = len(h)-1
    good = {x for x in range(len(h)) if all(i & x or m & x for i, m in beats.items())}
    mult = Counter(h[x] for x in good)
    rows, repairs = set(), []
    for x in range(len(h)//2):
        y = x if x in good else full ^ x
        assert y in good
        if mult[h[y]] > 1:
            repairs.append(y)
            y ^= full
            assert all(not z & ~y for z in range(len(h)) if h[z] == h[y])
        assert h[y] not in rows
        rows.add(h[y])
    return repairs


def small(n):
    labels = bits(n)
    pairs = [i | j for i, j in combinations(labels, 2)]
    t = 1 << (n-2)
    cases = Counter()
    checks = minimal = 0
    assert len(upsets(n)) == {2: 6, 3: 20, 4: 168}[n]
    for h in contractions(n):
        if any((x ^ y).bit_count() > 2 for x, y in enumerate(h)):
            continue
        empty = frozenset(p for p in pairs if not h[p])
        singles = frozenset(i for i in labels if not h[i])
        bound = len(set(h))
        count = len({y for x, y in enumerate(h) if any(x & p == p for p in empty)})
        assert count >= t or bound >= 2*t
        cases[count >= t, bound >= 2*t] += 1
        fams, total = guards(n, singles, empty)
        checks += total
        for fam in fams:
            assert len({h[x] for x in fam}) >= t
            minimal += 1
        # Choose the first winner on each nonempty pair.
        wins = {i: 0 for i in labels}
        for p in pairs:
            if h[p]:
                w = h[p] & -h[p]
                wins[w] |= p ^ w
        if all(wins[p & -p] & wins[p ^ (p & -p)] for p in empty):
            repair(h, wins)
        else:
            assert count >= t
    assert sum(cases.values()) == {2: 9, 3: 215, 4: 144464}[n]
    print("Labels", n, "(U reaches target, total reaches twice)", sorted(cases.items()))
    print("Guarded families", checks, "minimal tests", minimal)


def multiple():
    wins = dict(zip(bits(6), (36, 40, 34, 33, 15, 16), strict=True))
    h = [sum(i for i, mask in wins.items() if i & x and mask & x) for x in range(64)]
    assert [x for x in range(64) if x.bit_count() == 2 and not h[x]] == [3, 12]
    assert all((x ^ y).bit_count() <= 2 for x, y in enumerate(h))
    assert all(not y & ~h[x | i] for x, y in enumerate(h) for i in wins)
    assert all(not (wins[i] & j and wins[j] & i) for i in wins for j in wins)
    assert wins[1] & wins[2] and wins[4] & wins[8]
    repairs = repair(h, wins)
    assert repairs == [19, 28] and len(set(h)) == 42
    print("Six labels, replaced", repairs, "with their complements. Distinct 32 of 42 outputs.")


if __name__ == "__main__":
    multiple()
    for size in range(2, 5):
        small(size)
