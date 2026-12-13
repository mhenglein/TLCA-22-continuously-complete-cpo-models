"""Independent finite controls for C013. Standard Python, no Lean evaluation."""
from itertools import permutations, product
from math import factorial


def check(n):
    labels = tuple(range(n + 1))
    mask = (1 << (n + 1)) - 1
    points = [p for p in range(mask) if p.bit_count() < n]
    atoms = [1 << i for i in labels]

    def union(t):
        u = 0
        for x in t:
            u |= x
        return u

    def restrict(t, k):
        return union(t[:k] + t[k + 1:])

    def signature(t, isolated=False):
        u = union(t)
        if u.bit_count() < n:
            return (1 << n) - 1
        if u.bit_count() != n or any(x.bit_count() != 1 for x in t):
            return 0
        missing = (mask ^ u).bit_length() - 1
        if isolated:
            return 1 << missing if missing < n else 0
        return sum(1 << j for j in range(missing, n))

    faces = set()
    allowed = [0] * n
    for t in product(points, repeat=n):
        b = union(t).bit_count() < n
        if not b and all(restrict(t, k).bit_count() < n for k in range(n)):
            faces.add(t)
        s = signature(t)
        if s:
            assert b or t in faces
            for j in range(n):
                allowed[j] += (s >> j) & 1
    assert faces == set(permutations(atoms, n))
    assert len(faces) == factorial(n + 1)
    assert all(b - a == factorial(n) for a, b in zip(allowed, allowed[1:]))

    def move(a, b, x):
        # Delete a. The input b, if still present, becomes a.
        y = x & ~atoms[a]
        return (y & ~atoms[b]) | (atoms[a] if y & atoms[b] else 0)

    def preserves(f, isolated=False):
        assert all(x in points for x in f.values())
        assert all(a & b != a or f[a] & f[b] == f[a] for a, b in product(points, repeat=2))
        # By monotonicity a bounded tuple has bounded image.
        return all(signature(t, isolated) & ~signature(tuple(f[i] for i in t), isolated) == 0
                   for t in faces)

    edges = {(a, b) for a, b in product(labels, repeat=2)
             if preserves({x: move(a, b, x) for x in points})}
    assert edges == {(a, b) for a, b in product(labels, repeat=2) if b <= a}
    autos = [p for p in permutations(labels)
             if all((p[i], p[j]) in edges for i, j in edges)]
    assert autos == [labels]
    # With one isolated exception per test (missing labels 0,...,n-1),
    # only the exceptional label n is distinguished by the movement graph.
    plain = {(a, b) for a, b in product(labels, repeat=2)
             if preserves({x: move(a, b, x) for x in points}, isolated=True)}
    assert plain == {(a, b) for a, b in product(labels, repeat=2) if a == b or a == n}
    loose = sum(all((p[i], p[j]) in plain for i, j in plain) for p in permutations(labels))
    assert loose == factorial(n) > len(autos)

    bad = {x: move(0, n, x) for x in points}
    good = {x: move(n, n, x) for x in points}
    assert not preserves(bad) and preserves(good)
    assert bad[0] == good[0] == 0
    assert all(good[x] & x == good[x] for x in points)
    assert set(bad.values()) == set(good.values()) == set(range((1 << n) - 1))
    for x in points[1:]:
        y = next(a for a in atoms if not a & x)
        flip = {t: (y if x & t == x else 0) | (x if y & t == y else 0) for t in points}
        assert flip[x] == y and flip[y] == x and preserves(flip)
    print(f"n={n} ground={len(points)} tuples={len(points)**n} unbounded_faces={len(faces)}")
    print(f"  accepted={allowed} moves={len(edges)} permutations={len(autos)} isolated={loose} "
          f"swaps={len(points)-1} range={len(set(bad.values()))}")


if __name__ == "__main__":
    for arity in (2, 3, 4):
        check(arity)
    print("PASS finite ground data only")
