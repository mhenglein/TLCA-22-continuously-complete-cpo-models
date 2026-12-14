"""Exact comparisons and direct finite controls for C027. Python 3.11+."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm

from incidence_control import endpoint, subsets


def second(r, v):
    # Split a projected value by its actually missing labels.
    a, c = v[3]/(r-3), v[4]/(r-4)
    u = {}
    for j in range(4, r-1):
        b = r-j
        u[j] = min(v[j]/b, (v[j]-a-(b-2)*c)/2)
        assert b*u[j] <= v[j] and 2*u[j]+a+(b-2)*c <= v[j]
    assert u[4] == c-a/2 and u[5] >= c >= a
    assert list(u.values()) == sorted(u.values())
    yield "maximum", 3*u[5]+2*c+u[4]+(12+11)*a
    if r == 7:
        yield "exact", 6*u[5]+20*a
        return
    # Vary representatives directly on every subset of five colours.
    weight = F()
    for J in subsets(range(5), 1, 3):
        missing = 5-len(J)+len({0, 1}-J)
        if len(J) == 1:
            weight += u[missing]
        else:
            weight += min(c if missing >= 4 else a, 2*a)
    yield "five", weight
    fixed = 6*u[5]
    yield "six two", fixed+22*a
    yield "six one", fixed+5*c+16*a
    yield "six zero", fixed+6*c+14*a
    yield "small cover", 7*u[5]+20*a
    yield "large cover", 7*u[6]+17*a


def costs(m):
    v = {j: F(1, m-min(5, max(3, j))) for j in range(2, m-1)}
    p, c, d = v[2], v[4], v[5]
    u = {j: endpoint(m, m-j) for j in range(5, m-1)}
    common = sum(v[6-len(J)] for J in subsets(range(6), 2, 4))
    gain = sum(v[7-len(J)]-v[6-len(J)] for J in subsets(range(5), 2, 4))
    assert gain == 10*(d-p)
    yield "maximum", 6*d+common+7*p
    yield "six colours", 4*u[7]+2*u[6]+18*d+14*c+18*p
    seven = 7*u[6]
    yield "seven no sink", seven+18*c+35*p
    yield "seven zero", seven+common+gain+comb(4, 3)*(d-c)
    yield "seven one", seven+common+p+9*(d-p)
    yield "seven two", seven+common+2*p+8*(d-c)
    yield "seven three", seven+common+3*p
    yield "six-cover", 8*u[6]+common+min(p, gain)
    for r in range(7, m):
        base = r*u[r-1]+(u[7] if r == 7 else 0)
        if r >= 12:
            yield "large", base+max(0, 62-2*r)*p
            continue
        if r == 7:
            yield "seven-cover", common+min(base+min(p, gain), 3*u[6]+5*u[7])
        else:
            traces = sum(v[6-len(J)] for J in subsets(range(5), 2, 4))
            yield f"{r} free", base+traces+min(5*c+20*p, 6*c+18*p)
        for name, w in second(r, v):
            yield f"{r} {name}", base+r*w


def compare():
    scale = 2*lcm(*range(1, 32))*lcm(*range(1, 10))
    rows = []
    smallest = {}
    for m in range(9, 34):
        for name, w in costs(m):
            assert (w*scale).denominator == 1
            row = (2*m+1+m*w-109, m, name)
            assert row[0] > 0
            rows.append(row)
            key = name.split()[0] if name[0].isdigit() else name
            smallest[key] = min(smallest.get(key, row), row)
    assert min(rows) == (F(3, 44), 15, "8 free")
    outside = min(x for x in rows if not 13 <= x[1] <= 18)
    assert outside[0] > 1
    assert {m for d, m, _ in rows if d <= 1} == set(range(13, 19))
    print("Exact comparisons", len(rows))
    for row in smallest.values():
        print("excess", *row)
    print("outside 13 to 18", *outside)
    assert (8*endpoint(15, 8)+15*F(1, 11)+34*F(1, 12))*15+31 <= 109


def assignment(V, k, rule):
    rows = {S: rule(S) for S in subsets(V, 0, k-1)}
    for S, D in rows.items():
        assert S <= D < V and all(rows[S-{x}] <= D for x in S)
    return rows


def nested(m, r):
    # A projected rank-six example. All positions on the value missing
    # X are used. Its payer is a largest pair with every position used.
    V = frozenset(range(r))
    X = frozenset({0, 1})
    D = V-X
    H = frozenset(range(2, r-4))

    def C(S):
        if len(S) < 2:
            return S
        return S | (D if len(S & D) >= 4 else H)

    tab = assignment(V, 6, C)
    pairs = {S: Y for S, Y in tab.items() if len(S) == 2}
    middle = {Y for S, Y in tab.items() if 2 <= len(S) <= 4}
    exclusive = {S for S in pairs if all(T == S or not S <= B for T, B in pairs.items())}
    payers = {pairs[S] for S in exclusive}
    assert len(payers) == len(exclusive) and X in exclusive
    p, c = F(1, m-3), F(1, m-4)
    a, t = p/(r-3), c/(r-4)
    weights = {}
    for Y in middle:
        used = set().union(*(S for S, R in tab.items() if R == Y and 2 <= len(S) <= 4))
        ends = set().union(*(S for S, R in pairs.items() if R == Y))
        assert ends <= used <= Y
        b = len(Y)
        budget = F(1, m-min(5, max(3, r-b)))
        w = budget/b
        if Y in payers:
            assert len(ends) == 2
            w = min(w, (budget-a-(b-2)*t)/2)
        total = w*len(ends)+(t if b <= r-4 else a)*len(used-ends)
        if total > budget:
            assert V-Y in exclusive and total == budget+a
        if Y in payers:
            assert total+a <= budget
        weights[Y] = total-budget
    assert sum(weights.values()) <= 0
    assert weights[D] == a and weights[pairs[X]] == -a
    return a


def exchange(k):
    # Two nonfree sets linked by a swap. The second table drops only
    # the mixed-list premise. The second omission then fails.
    V, Y = frozenset(range(k+2)), frozenset(range(1, k))
    i, a, b, h, g = 0, 1, 2, k, k+1
    W = (Y-{a}) | {h}
    for mixed in (True, False):
        def rule(S):
            U = set(S)
            if i in S:
                if a in S or (mixed and h in S):
                    U.add(a)
                    U.add(h)
                if b in S or not mixed:
                    U.add(g)
            if Y-{a} <= S:
                U.add(a)
            if W-{b} <= S:
                U.add(b)
            return frozenset(U)

        tab = assignment(V, k, rule)
        assert a in tab[Y-{a}] and b in tab[W-{b}]
        assert h not in tab[(Y-{a}) | {i}]
        rows = {J: tab[J | {i}] for J in subsets(Y, 2, k-3)}
        assert all(D & Y == J and (h in D) == (a in J) for J, D in rows.items())
        assert all(tab[P | {i, h}] in rows.values()
                   for P in subsets(Y-{a}, k-4, k-4)) == mixed
        choices = {(j, x) for j in Y-{a} for x in V-Y-{h}
                   if all(x not in D for J, D in rows.items() if j not in J)}
        assert choices == ({(b, g)} if mixed else set())


def controls():
    for r in range(7, 12):
        print("Full transfer at m=15, r =", r, "amount", nested(15, r))
    # The hypotheses of the common omission lemma on Y alone.
    for k in range(5, 10):
        V = frozenset(range(k+1))
        Y = frozenset(range(1, k))
        tab = assignment(V, k, lambda S: S | {1} if Y-{1} <= S else S)
        assert 1 in tab[Y-{1}]
        for J in subsets(Y, 2, k-3):
            assert tab[J | {0}] & Y == J
            if 1 not in J:
                assert k not in tab[J | {0}]
    print("Common omission on a specified nonfree set at ranks 5 to 9")
    for k in range(6, 10):
        exchange(k)
    print("Exchange and failure without the mixed list at ranks 6 to 9")
    # With a free set, many maximum exclusive pairs can share an endpoint.
    V, H = frozenset(range(8)), frozenset(range(3))
    Y = V-H
    tab = assignment(V, 6, lambda S: S | H if 0 in S else S)
    for x in Y:
        X = frozenset({0, x})
        assert tab[X] == H | {x} and x not in tab[Y-{x}]
        assert all(S == X or not X <= B for S, B in tab.items() if len(S) == 2)
    print("Free set with", len(Y), "maximum exclusive pairs through 0")


if __name__ == "__main__":
    compare()
    controls()
