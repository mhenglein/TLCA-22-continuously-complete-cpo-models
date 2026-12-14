"""Two small obstructions and an incidence test for A034, independent of C026."""
from itertools import combinations
from math import ceil
from fractions import Fraction as F


def cube(m, d, outputs, top):
    V = frozenset(range(m))
    H = {frozenset(S): frozenset() for size in range(d+1)
         for S in combinations(V, size)}
    assert m == d+2
    H.update({V-{i}: frozenset({x}) for i, x in enumerate(outputs)})
    H[V] = frozenset(top)
    for X in H:
        assert H[X] <= X and bool(H[X]) == (len(X) > d)
        assert all(H[Y] <= H[X] for Y in H if Y <= X)
    return V, H


def support():
    V, H = cube(4, 2, (1, 0, 3, 2), range(4))
    E = {H[V-{i}] for i in V}
    K = {2, 3}
    assert all(H[S] & K == K & S for S in H if V-K <= S)
    assert E == {frozenset({i}) for i in V}
    print("Four labels. Free pair", sorted(K), "independence number 0",
          "unions", 2**len(E), "outputs", len(set(H.values())))
    V, H = cube(3, 1, (1, 0, 0), (0, 1))
    U = frozenset().union(*(H[V-{i}] for i in V))
    restricted = {H[T] for T in H if T <= U}
    projected = {H[T | (V-U)] & U for T in H if T <= U}
    assert (U, len(restricted), len(projected)) == ({0, 1}, 2, 4)
    print("Three labels. Restriction", len(restricted), "adjoin before projecting", len(projected))


def alignment():
    print("m  e  r  b  ceiling  stronger  left  right")
    for m, e, r, b in [(13, 8, 6, 7), (14, 8, 6, 8), (15, 8, 8, 8),
                        (16, 9, 9, 8), (17, 9, 9, 9), (18, 10, 10, 9),
                        (19, 10, 10, 10)]:
        j = m-b
        q = ceil(F(e*m, b))
        need = j*e+(r-5)*(e-1)
        available = (j-3)*(q-1)
        assert need > available
        print(m, e, r, b, q, 1+ceil(F(need, j-3)), need, available)


if __name__ == "__main__":
    support()
    alignment()
