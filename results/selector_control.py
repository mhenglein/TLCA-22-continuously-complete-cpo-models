"""Direct checks for C024. Python 3.11+, no solver, input files or seeds."""
from collections import Counter
from itertools import combinations, product


def subsets(v):
    return [frozenset(t) for n in range(len(v)+1) for t in combinations(v, n)]


V = frozenset(range(4))
groups = (frozenset((4, 5)), frozenset((6, 7, 8)), frozenset((9, 10, 11)))
flags = frozenset(range(4, 12))
states = subsets(range(3))
inputs = subsets(V)


def state(f):
    return frozenset(i for i, group in enumerate(groups) if group <= f)


def row(s, x):
    # Generate the outputs from all forced inclusions on pairs and triples.
    keep = set()
    for i in V:
        t = V - {i}
        j = (i + 1) % 4
        w = (i + 2) % 4
        if t <= x:
            keep.add(j)
            if 0 in s:
                keep.add((i - 1) % 4)
        if 1 + i % 2 in s and t - {j} <= x:
            keep.add(w)
    return frozenset(keep)


def H(x):
    f = flags & x
    return f | row(state(f), x & V)


def filters():
    # All 2^16 candidates. No colours or clash witnesses from the Lean proof.
    return [u for u in map(frozenset, subsets(inputs))
            if all(any(a <= b for a in u) == (b in u) for b in inputs)]


def distinct(s, u):
    return len({row(s, x) for x in u}) == len(u)


def mask(x):
    return sum(2**i for i in x)


def transfers(s):
    # Check the extension used in the matching argument.
    def larger(x):
        if s:
            return x | ({1, 2} if s == {1} else {0, 1})
        if 2 not in x:
            return V - ({2} if 3 in x else {3})
        if 1 not in x:
            return V - {1}
        return V if 0 in x else V - {0}
    assert all(x <= larger(x) <= V and len(larger(x)) >= (2 if s else 3) for x in inputs)
    loads = Counter(row(s, larger(x)) for x in inputs)
    assert max(loads.values()) <= 4


def reset(x):
    if len(x) <= 2:
        return frozenset()
    if len(x) == 3:
        return frozenset({sorted(x)[1] if x <= flags else min(H(x))})
    return H(x)


def normalized(table, selected):
    # The base case of the power argument, with a changed first layer.
    J = {x: reset(x) for x in table}
    assert set(J.values()) == set(table.values())
    assert all(y <= table[x] and len(x-y) <= 2 for x, y in J.items())
    assert all(J[x] <= J[x | {i}] for x in J for i in (V | flags)-x)
    assert all(len(J[x]) == 1 for x in J if len(x) == 3)
    for i in V | flags:
        assert any(len(x) == 3 and J[x] == {i} for x in J)
        assert any(len(x) == 3 and i in x-J[x] for x in J)
    assert all(len(x & V) >= 2 for x in selected)
    for x in J:
        if len(x & V) >= 2:
            assert J[x] == table[x]
        else:
            i = min(x & V, default=0)
            a = flags | {i}
            b = a | {(i+2) % 4}
            assert x <= a < b and J[a] == J[b]
    print("Reset at r=1. Same image, same selector bound, all labels win and lose on triples.")


def main():
    ups = filters()
    assert len(ups) == 168
    weights = Counter(state(f) for f in subsets(flags))
    # Every slice must remain injective at every larger state. Enumerate
    # its options first, and then find simultaneous maximizers.
    optimum = {}
    for s in sorted(states, key=mask):
        transfers(s)
        valid = [u for u in ups if all(distinct(t, u) for t in states if s <= t)]
        n = max(map(len, valid))
        optimum[s] = [u for u in valid if len(u) == n]
        print("state", mask(s), "slices", weights[s], "outputs", len({row(s, x) for x in inputs}),
              "maximum", n)
    for us in product(*(optimum[s] for s in states)):
        chosen = dict(zip(states, us, strict=True))
        if all(chosen[s] <= chosen[t] for s in states for t in states if s <= t):
            break
    else:
        raise AssertionError("No simultaneous maximizers")
    full = subsets(V | flags)
    table = {x: H(x) for x in full}
    ys = set(table.values())
    selected = {x for x in full if x & V in chosen[state(x & flags)]}
    assert len(selected) == sum(len(optimum[s][0]) * weights[s] for s in states) == 971
    assert len({table[x] for x in selected}) == len(selected)
    assert min(map(len, selected)) == 3
    assert all(table[x] <= x and len(x - table[x]) <= 2 for x in full)
    assert all(not table[x] for x in inputs if len(x) <= 2)
    assert H(frozenset({4})) == {4}  # Before resetting small inputs.
    assert all(table[x] == x for x in full if len(x) >= 11)
    assert {table[x] for x in full if len(x) == 3 and len(table[x]) == 1} == {
        frozenset({i}) for i in V | flags}
    assert all(table[x] <= table[x | {i}] and (x not in selected or x | {i} in selected)
               for x in full for i in (V | flags) - x)
    assert len(ys) == 1468
    assert {y for y in ys if len(y) >= 2} <= {table[x] for x in full if len(x) >= 4}
    assert all(any(row(s, x) == y and len(x) >= 2 for x in inputs)
               for s in states for y in {row(s, x) for x in inputs})
    good = [x for x in full if all(i in table[x | {i}] for i in (V | flags) - x)]
    assert min(map(len, good)) == 3
    print("All 4096 inputs and 24576 cover edges pass. 1468 outputs, maximum 971 < 1024.")
    normalized(table, selected)
    # Independent cross-check of the two notions of query depth.
    assert all(len({y & b for y in ys}) < 1024 for b in full if len(b) == 10)
    assert len({y & (flags | {0}) for y in ys}) == 512
    for s in states:
        pair = {1, 2} if s == {2} else {0, 1}
        assert len({row(s, x) & pair for x in inputs}) == 4
    print("Fixed trace dimension 9. Eight flags then two conditional questions work.")


if __name__ == "__main__":
    main()
