"""Direct tests for the top two input sizes in C029, not a search for models."""
from common_core_control import bits, first, subsets


def check(d):
    s, k = d+2, 2*d+4
    i, z = 1 << (k-1), 1 << (k-2)
    T = (1 << s)-1
    J = ((1 << d)-1) << s
    Y = T | J | z
    P, holes = J << (d+2), J << (2*d+2)
    V = Y | i | P | holes
    L = 7
    assert V == (1 << (k+2*d))-1 and P & holes == 0
    core = list(bits(J))
    tag = {y: y << (d+2) for y in core}

    def wins(steps):
        return {x: sum(y for j, y in enumerate(core)
                       if (j < 7 and a < 7 and (j-a) % 7 in steps) or (j >= 7 and j > a))
                for a, x in enumerate(core)}

    good = wins({1, 2, 4})
    for x in core:
        assert (J & ~(good[x] | x)).bit_count() >= 3
        for y in core:
            if y == x:
                continue
            assert bool(good[x] & y) != bool(good[y] & x)
            assert J & ~(x | y | good[x] | good[y])

    def base(S):
        R = S
        if S & (T | J) == T | J:
            R |= z
        if S & i and S != i:
            used = (S & P) >> (d+2)
            R |= P | used | ((S & P) << d)
            # Symmetric contraction. Erase all of A if its size is <= d.
            if S & J == J and S & T and (T & ~S).bit_count() <= d:
                R |= T
        return R

    def extra(S, graph):
        R = P
        if not S & P and S & (z | holes):
            for x in bits(S & J):
                R |= graph[x]
            if (S & J).bit_count() <= 1:
                R |= L
        return R

    def C(S, graph=good):
        R = base(S)
        n = S.bit_count()
        if n == k-2:
            R |= extra(S, graph)
        if n == k-1:
            for x in bits(S):
                R |= extra(S ^ x, graph)
        return R

    # Scan each core pattern, every choice of at most one input tag, both
    # flags and counts in each interchangeable group. Distinguish the hole
    # belonging to the sole tag, if present. Two input tags prevent the
    # extra rule on every predecessor (apart from adjoining P itself).
    inspected = witnesses = 0
    for p in [0, *bits(P)]:
        special = p << d
        for j in subsets(J):
            for flags in subsets(i | z | special):
                for a in range(4):
                    for b in range(s-2):
                        pre = p | j | flags | first(L, a) | first(T ^ L, b)
                        for n in (k-2, k-1):
                            w = n-pre.bit_count()
                            if not 0 <= w <= (holes ^ special).bit_count():
                                continue
                            S = pre | first(holes ^ special, w)
                            R = C(S)
                            assert S.bit_count() == n and S & ~R == 0
                            assert R & ~V == 0 and R.bit_count() <= n+2*d
                            inspected += 1
                            if n == k-1:
                                assert all(C(S ^ b) & ~R == 0 for b in bits(S))
                                assert any(C(S ^ b) & b for b in bits(S))
                                witnesses += 1
    # Compare every actual input of the encoded family and the largest
    # possible listed inputs. Smaller listed inputs cannot be affected.
    for A in subsets(T):
        S = i | J | (T ^ A)
        assert C(S) == base(S)
    for x in bits(Y):
        for y in bits(Y ^ x):
            D = Y ^ x ^ y
            S = i | (D & ~J) | sum(tag[t] for t in bits(D & J))
            assert C(S) == base(S) and C(S) & Y == D
    # Cyclic steps 1,2,3 preserve indegrees but a pair has no common
    # predecessor. The two one-core predecessors insert all three markers.
    bad = wins({1, 2, 3})
    S = i | z | holes | (T ^ L) | core[0] | core[3]
    assert S.bit_count() == k-1 and C(S, bad) == V and C(S) != V
    print("d", d, "s", s, "k", k, "representatives", inspected,
          "nonfree checks", witnesses, "bad pair gives full value")


if __name__ == "__main__":
    check(7)
    check(8)
