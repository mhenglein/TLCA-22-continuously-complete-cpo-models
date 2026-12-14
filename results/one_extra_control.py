"""Exact comparisons and controls for C028, Python 3.11 or later."""
from fractions import Fraction as F
from itertools import combinations

from incidence_control import endpoint, subsets
from repricing_control import assignment, costs as previous


def costs(m):
    # Retain the C027 rows unless the paper changes their estimates.
    v = {j: F(1, m-min(5, max(j, 3))) for j in range(2, m-1)}
    p, c, d = v[3], v[4], v[5]
    u, t = endpoint(m, m-6), endpoint(m, m-7)
    T = 15*c+35*p
    for row, w in previous(m):
        if row == 'seven zero':
            # Enumerate the indices and their two independent omissions.
            w = 7*u+sum(v[6-j+len({0, 1}-set(J))]
                        for j in (2, 3, 4) for J in combinations(range(6), j))
            assert w == 7*u+T+18*(d-c)+17*(c-p)
        if row in ('six-cover', 'seven-cover'):
            # At seven retain the sharper extra t-u of C027.
            # The Lean list takes the common weaker base 8*u for both.
            base = 8*u+(t-u if row == 'seven-cover' else 0)
            yield row+' count', base+T+min(2*p, 10*(d-p))
            yield row+' small', 5*u+3*t+T+p
            continue
        if row == '8 free':
            for s, w1 in enumerate((5*c+20*p, 6*c+20*p, 7*d+17*p), 5):
                yield '8 free '+str(s), 8*t+10*c+15*p+w1
            continue
        if row.endswith(' maximum'):
            r = int(row.split()[0])
            a, g = p/(r-3), c/(r-4)
            U = min(d/(r-5), (d-a-(r-7)*g)/2)
            first = 3*U+3*g+23*a
            discounted = 4*U+2*g-a/2+23*a
            gain = min(a/2, U-g)
            assert gain >= 0 and first-a/2+gain == min(first, discounted)
            w += r*gain
        yield row, w


def compare():
    best = {}
    rows = []
    for m in range(9, 34):
        estimates = dict(costs(m))
        # C028 and Lean can charge the six-cover row at seven too.
        # Check explicitly that this weaker common row is in our count.
        u = endpoint(m, m-6)
        p, c, d = F(1, m-3), F(1, m-4), F(1, m-5)
        common = 8*u+15*c+35*p+min(2*p, 10*(d-p))
        assert estimates['six-cover count'] == common <= estimates['seven-cover count']
        for case, w in costs(m):
            row = (m*w+2*m+1-110, m, case)
            assert row[0] > 0
            rows.append(row)
            key = case.split()[0] if case[0].isdigit() else case
            best[key] = min(best.get(key, row), row)
    assert min(rows) == (F(7, 88), 15, 'seven one')
    assert {m for e, m, _ in rows if e <= 1} == set(range(13, 20))
    print("Comparisons", len(rows))
    for v in best.values():
        print("Excess over 110", *v)
    print("Outside 13 to 19", *min(row for row in rows if not 13 <= row[1] <= 19))
    # Each revision is needed for this particular set of estimates.
    for kind in ('seven zero', 'six-cover', 'seven-cover', '8 free', '9 maximum'):
        old = min((m*w+2*m+1-110, m) for m in range(9, 34)
                  for name, w in previous(m) if name == kind)
        assert old[0] <= 0
        print("Previous", kind, *old)


def test_extension(k, mode):
    # C differs from the trace list on exactly one or exactly two values
    # over U. All assumptions refer to the actual assignment on full V.
    i, h = 0, k
    Y = frozenset(range(1, k))
    U = Y-{k-1}
    J = frozenset(range(1, k-2)) if mode == "top" else frozenset({1, 2})
    block = U if mode == "one" else U-{k-2}
    V = frozenset(range(k+max(1, len(U)-len(J))))
    actual = assignment(V, k, lambda S: S | block if i in S and J <= S else S)
    D = {L: L | {i, h} if J <= L else L | {i} for L in subsets(Y, 2, k-3)}
    assert all((Z & Y) == L for L, Z in D.items())
    assert all(D[L] <= D[K] for L in D for K in D if L <= K)
    assert h not in actual[U | {i}] and h in D[J]
    extra = {actual[K | {i}] for K in D if K <= U} - set(D.values())
    assert len(extra) == (2 if mode == "two" else 1)
    E = actual[J | {i}]
    assert E in extra
    forced = all(actual[frozenset({i, x})] <= E for x in U)
    assert forced == (mode == "one")
    assert (len(J) <= k-4) == (mode != "top")


def test_outside(k, exclusive):
    V = frozenset(range(k+1))
    i, j, h = 0, 1, 2
    W = V-{i, j, h}

    def rule(S):
        if {i, j} <= S:
            return S | {h}
        if W <= S or (not exclusive and {i, 3} <= S):
            return S | {j}
        return S

    tab = assignment(V, k, rule)
    B = tab[frozenset({i, j})]
    assert B == V-W and len(B) == len(V)-k+2
    assert j in tab[W] and h not in tab[W | {i}]
    covering = {S for S, Z in tab.items() if len(S) == 2 and {i, j} <= Z}
    assert (len(covering) == 1) == exclusive
    outside = [tab[frozenset({i, x})] for x in W]
    assert all(h not in Z for Z in outside)
    assert all(len(Z) < len(B) for Z in outside) == exclusive


def test_profile(k, width, loss):
    # Equality in the exponential estimate for abstract lists. Only
    # the extensions of the specified J are counted.
    i, z, h = 0, k-1, k
    Y = frozenset(range(1, k))
    U = Y-{z}
    J = frozenset(range(1, width+1))
    W = U-J
    s = len(W)
    Z = frozenset(sorted(W)[:loss-1])
    V = frozenset(range(k+max(1, loss-1)))

    def rule(S):
        if (loss == 1 and i in S) or U <= S:
            return S | {z}
        return S | Z if J | {i} <= S else S

    actual = assignment(V, k, rule)
    assert z in actual[U] and h not in actual[U | {i}]
    D = {L: L | {i, h} if J <= L else L | {i} for L in subsets(Y, 2, k-3)}
    assert all((R & Y) == L for L, R in D.items())
    assert all(D[L] <= D[K] for L in D for K in D if L <= K)
    assert h in D[J]
    B = {x: actual[frozenset({i, x})] for x in U}
    assert len(V-set().union(*B.values())) == loss
    outputs = set()
    for A in subsets(W, 1, s):
        value = actual[(U-A) | {i}]
        assert value not in D.values()
        H = {x for x in U if not B[x] <= value}
        assert H == A-Z
        outputs.add(value)
    assert len(outputs) == (2**s-1 if loss == 1 else 2**(s-loss+1))


if __name__ == "__main__":
    compare()
    for k in range(6, 10):
        for mode in ("one", "two", "top"):
            test_extension(k, mode)
        for exclusive in (True, False):
            test_outside(k, exclusive)
    print("Ranks 6 to 9: forced containment, two failures and outside-pair controls pass")
    checked = 0
    for k in range(6, 10):
        for width in range(2, k-2):
            for loss in range(1, k-2-width+1):
                test_profile(k, width, loss)
                checked += 1
    print("Sharp profiles on abstract lists", checked)
    for k in range(6, 10):
        # Here t would be zero. Only the unconditional half bound is used.
        test_profile(k, k-3, 2)
    print("Boundary s=1, lambda=2: ranks 6 to 9 pass")
