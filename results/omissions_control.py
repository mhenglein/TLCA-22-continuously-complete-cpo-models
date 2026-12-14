"""Independent controls for C023. Python 3.11+, no solver or external data."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def subsets(labels, lo, hi):
    for n in range(lo, hi+1):
        yield from map(frozenset, combinations(labels, n))


def vary(k, w):
    """Enumerate actual colour sets. One representative colour gives one value."""
    total = F()
    for J in subsets(range(k-1), 1, k-3):
        j = k-1-len(J)
        single = w[j+len({0, 1}-J)]
        total += single if len(J) == 1 else min(single, 2*w[j])
    return total


def nine():
    w = {j: F(420, 9-j) for j in range(2, 8)}
    a, b, c, d, e, f = w.values()
    base = 6*d + 10*b + 10*a
    rows = (3*d+3*c+12*b+11*a, vary(6, w), base+2*a, base+a+5*(c-b),
            base+9*(c-b)+3*(e-d), base+d+c-b, 7*e+11*b+7*a, 8*(f+b+a))
    assert rows == (2067, 2203, 2050, 2060, 2161, 2049, 2170, 2720)
    slack = 44*420 - 9*min(rows)
    assert 2*(rows[0]-min(rows)) <= slack < 3*(rows[0]-min(rows))
    assert slack == 39 < 2*(d-c)
    assert 2*(e-d-(c-b)) > slack and d-(c-b) > slack
    # Independently list every possible block once two disjoint blocks
    # are fixed. At the ninth vertex six compatible choices would be needed.
    U = frozenset(range(9))
    B, D = frozenset(range(4)), frozenset(range(4, 8))
    allowed = [X for X in subsets(U, 4, 4) if len(X&B) != 1 and len(X&D) != 1]
    through = [X for X in allowed if 8 in X]
    cross = [X for X in allowed if 0 in X and 4 in X]
    cap = max(sum(len(X&Y) != 1 for Y in through) for X in cross)
    assert (len(through), len(cross), cap) == (8, 9, 4)
    print("Nine labels. Costs", *map(int, rows), "slack", slack,
          "maximum through the ninth with one cross block", cap)


def no_free(r, w):
    a, b, c, d = (w[j] for j in range(2, 6))
    yield "largest", 3*d + 3*c + 12*b + 11*a
    base = 6*d + 10*b + 10*a
    if r == 7:
        yield "exact pairs", base
        return
    yield "five colours", vary(6, w)
    yield "two extra", base + 2*a
    yield "one extra", base + a + 5*(c-b)
    yield "no extra", base + 6*(c-b)
    yield "small cover", base + d
    yield "large cover", 7*w[6] + 8*b + 9*a


def costs(m):
    v = {j: F(1, m-j) for j in range(2, m-1)}
    identity = sum(comb(6, s)*v[6-s] for s in range(1, 5))
    yield "largest", identity + 8*v[2]
    yield "six colours", vary(7, v)
    common = identity - 6*v[5]
    yield "seven, two extra", 7*v[6] + common + 2*v[2]
    yield "seven, fixed", 7*v[6] + common + 9*(v[5]-v[3])
    gain = min(v[2], v[7]-v[6], v[5]-v[4])
    assert gain == v[5]-v[4]
    yield "six-cover", 8*v[6] + common + gain
    if m == 14:
        assert 2*m+1+m*(8*v[6]+common) <= 107
    for r in range(7, m):
        base = r*v[r-1]
        if r >= 12:
            yield "at least twelve", base + max(0, 62-2*r)*v[2]
            continue
        if r == 7:
            base += v[7]
        traces = sum(comb(5, s)*v[6-s] for s in range(2, 5))
        link = 5*v[4] + 10*v[3] + (10 if r == 7 else 9)*v[2]
        yield f"{r} free", base + traces + link
        shift = v[2] if r == 9 else F()
        g = {j: (v[j]-shift)/(r-j) for j in range(2, r-1)}
        assert list(g.values()) == sorted(g.values()) and g[2] >= 0
        if r == 9:
            assert g[4] > 2*g[3]  # Multiple values can be cheaper.
        for case, bound in no_free(r, g):
            yield f"{r} {case}", base + 45*shift + r*bound


def comparison():
    minima = {}
    tested = 0
    for m in range(9, 34):
        for case, cost in costs(m):
            key = case.split()[0] if case[0].isdigit() else case
            diff = 2*m+1 + m*cost - 107
            assert diff > 0, (case, m, diff)
            candidate = (diff, m, case)
            minima[key] = min(minima.get(key, candidate), candidate)
            tested += 1
    print("Exact comparisons", tested)
    for diff, m, case in minima.values():
        print("least excess", diff, "at", m, case)
    assert min(minima.values()) == (F(15, 143), 15, "8 largest")


def controls():
    # Proper, extensive assignment with intersecting incident values.
    V = frozenset(range(6))
    blocks = ({0, 1, 2}, {0, 2, 3}, {0, 4, 5})
    parts = ({0, 1}, {2, 3}, {4, 5})
    def C(S):
        if 0 not in S or len(S) < 2:
            return S
        return frozenset().union(*(B for B, P in zip(blocks, parts) if P & (S-{0})))
    inputs = list(subsets(V, 0, 3))
    for S in inputs:
        assert S <= C(S) < V
        assert all(C(T) <= C(S) for T in inputs if T <= S)
        assert sum(not P <= C(S) for P in parts) <= len(V-C(S))
    assert parts[1] & C({0, 1}) and not parts[1] <= C({0, 1})
    assert {C(S) for S in inputs if 0 in S and len(S) == 2} == set(map(frozenset, blocks))
    # A real nine-label instance with no free five-set.
    W = range(9)
    def cycle(S):
        return S if len(S) <= 1 else S | {3*(x//3)+(x+1)%3 for x in S}
    full = list(subsets(W, 0, 5))
    for S in full:
        assert S <= cycle(S) < set(W)
        assert all(cycle(S-{x}) <= cycle(S) for x in S)
        if len(S) == 5:
            assert any(x in cycle(S-{x}) for x in S)
    middle = len({cycle(S) for S in full if 2 <= len(S) <= 4})
    assert middle >= 45
    print("Overlapping parts verified. Three triangles have", middle, "middle values.")


if __name__ == "__main__":
    nine()
    comparison()
    controls()
