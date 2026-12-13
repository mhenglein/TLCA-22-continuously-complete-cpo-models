"""Arithmetic controls for C017, independent of the Lean case split.

Find the minima of the inequalities by direct enumeration. A feasible
tuple of counts need not be realized by a table or a model.
"""
from itertools import combinations


def local_bounds():
    # For r >= 23 the totals alone suffice. Below 23, q or n >= 23
    # cannot give a smaller total. Use the least q for each r.
    rows = []
    for r in range(5, 23):
        q = next(q for q in range(24) if 4*r <= (r-3)*q)
        n = next(n for n in range(q, 24) if 10*r+q <= (r-2)*n)
        rows.append((r+q, r+n))
    a, b = map(min, zip(*rows))
    assert (a, b) == (14, 23)
    print("Local minimum sums", a, b)
    return a, b


def global_bounds(a, b):
    # Each candidate below 63 has m <= 30 and Q <= P <= N < 63.
    # Look for the least total allowed by the three inequalities.
    print("m Q P N total")
    feasible = []
    for m in range(8, 31):
        rows = ((n, p, q)
                for n in range(63 - 2*m - 1)
                for p in range(n+1) if b*m+p <= n*(m-2)
                for q in range(p+1) if 5*m <= q*(m-4)
                and a*m+q <= p*(m-3) and b*m+p+q <= n*(m-2))
        best = min(rows, default=None)
        if best is not None:
            n, p, q = best
            print(m, q, p, n, 2*m+1+n)
            feasible.append((m, 2*m+1+n))
    assert [m for m, _ in feasible] == list(range(8, 17))
    assert min(total for _, total in feasible) == 54


def sets(v, k):
    return [frozenset(u) for j in range(k) for u in combinations(sorted(v), j)]


def check_table(v, x, f):
    # The order is inclusion. Verify the reduced table on every valid
    # input and the full cover, including unused coatom witnesses.
    inputs = sets(v, 6)
    assert all(w < v for w in x)
    assert all(v-{i} in x and f(frozenset([i])) == {i} for i in v)
    assert all(u <= f(u) and f(u) in x for u in inputs)
    assert all(f(u) <= f(w) for w in inputs for u in sets(w, len(w)+1))
    layers = [{f(u) for u in inputs if 2 <= len(u) <= k} for k in (2, 3, 4)]
    outside = {frozenset()} | {frozenset([i]) for i in v} | {v-{i} for i in v}
    assert not (outside & layers[2])
    assert len(outside) == 2*len(v)+1
    q, p, n = map(len, layers)
    m = len(v)
    assert all(sum(i in w for w in layer) >= b
               for layer, b in zip(layers, (5, 14, 23)) for i in v)
    assert m*5 <= q*(m-4) and m*14+q <= p*(m-3) and m*23+q+p <= n*(m-2)
    print("Reduced table", m, q, p, n, len(x))


def examples():
    v = frozenset(range(6))
    check_table(v, set(sets(v, 6)), lambda u: u)
    v = frozenset(range(8))
    fixed = frozenset([0, 1])

    def f(u):
        return u if len(u) < 2 else u | fixed

    x = {f(u) for u in sets(v, 6)} | {v-{i} for i in v}
    assert f(frozenset([2, 3])) == f(frozenset([0, 2, 3])) == f(frozenset([0, 1, 2, 3]))
    check_table(v, x, f)


if __name__ == "__main__":
    global_bounds(*local_bounds())
    examples()
