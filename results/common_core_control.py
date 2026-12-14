"""Direct finite tests for C029. Only the three-label map sweep is exhaustive."""
from itertools import product

from chain_control import contractions


def bits(x):
    while x:
        b = x & -x
        yield b
        x -= b


def subsets(x):
    t = x
    while t:
        yield t
        t = (t-1) & x
    yield 0


def first(x, n):
    return sum(list(bits(x))[:n])


def optimum(s, r, d):
    if d == 0:
        return 2**s-1-2**(s-r)
    if d < r:
        return 2**(s-d)-2**(s-r)
    return 2**max(0, s-d-1)


def sharp(T, X, d):
    q = min(d, X.bit_count()-1)
    # Delete the earliest elements within each of two separate quotas.
    return {A: A ^ first(A & X, q) ^ first(A & ~X, d-q) for A in subsets(T)}


def verify(s, c, r, d, H, equality, bad=False):
    """T has s variable labels, J has c core labels and X marks r alternatives."""
    k = s+c+2
    T, J, z, i = (1 << s)-1, ((1 << c)-1) << s, 1 << (k-2), 1 << (k-1)
    X = (1 << r)-1
    U, Y, j = T | J, T | J | z, J & -J
    # Check H directly, independently of the outputs of the assignment.
    for A in subsets(T):
        assert H[A] & ~A == 0 and (A ^ H[A]).bit_count() <= d
        assert all(H[A ^ b] & ~H[A] == 0 for b in bits(A))

    if d:
        a = min(s-1, d) if equality else d
        hosts = j | first(T ^ H[T], a-1) if equality else J
        if bad:
            hosts = 2  # the second variable, which can survive
        assert hosts.bit_count() == a
        tags = {y: 1 << (k+n) for n, y in enumerate(bits(hosts))}
        P = sum(tags.values())
        holes = ((1 << d)-1) << (k+a)
        owner = dict(zip(bits(holes), bits(hosts)))
        owner.update({b: j for b in bits(holes) if b not in owner})
        if bad:
            owner = {b: 2 for b in bits(holes)}
        h = next(b for b, y in owner.items() if y == (2 if bad else j))

        def C(S):
            R = S
            if S & i and S != i:
                R |= P
                for y, p in tags.items():
                    if S & p:
                        R |= y
                for b, y in owner.items():
                    if S & tags[y]:
                        R |= b
                if S & J == J and S & X:
                    A = T & ~S
                    R |= A ^ H[A]
            if S & U == U:
                R |= z
            return R
    else:
        P, h = 1 << k, 1 << (k+1)
        tags, holes = {j: P}, h

        def C(S):
            R = S
            if S & i:
                if S & j:
                    R |= P | z
                if S & P:
                    R |= j | h
                if S & z:
                    R |= h
            if S & U == U:
                R |= z
            return R

    V = Y | i | P | holes
    m = V.bit_count()
    tab = {S: C(S) for S in subsets(V) if S.bit_count() < k}
    if bad:
        assert tab[i | J | 4 | P | z] == V
        return
    for S, R in tab.items():
        assert S & ~R == 0 and R != V and R & ~V == 0
        assert R.bit_count() <= m-k+S.bit_count()
        assert all(tab[S ^ b] & ~R == 0 for b in bits(S))
        if S.bit_count() < 2:
            assert S == R
    assert tab[U] & z and not (tab[U | i] & h)
    incident = {tab[i | b] for b in bits(V ^ i)}
    assert all((R & Y).bit_count() <= 1 for R in incident) == bool(d)
    actual = 0
    for x in bits(U):
        actual |= tab[i | x]
    assert (V ^ actual).bit_count() == d+1
    B = {y: tab[i | tags.get(y, y)] for y in bits(Y)}
    covered = 0
    for y, R in B.items():
        assert R & Y == y
        assert all(R == E or R & ~E for E in incident)
        covered |= R
    assert covered == V
    # Every smaller cover would force a full value on an input of size < k.
    D = {}
    for L in subsets(Y):
        if 2 <= L.bit_count() <= k-3:
            inp = i | sum(tags.get(y, y) for y in bits(L))
            D[L] = tab[inp]
            assert D[L] & Y == L
    assert all(D[J | x] & h for x in bits(X))
    out = set()
    for A in subsets(T):
        if not A or A & X == X:
            continue
        R = tab[i | (U ^ A)]
        assert R not in incident and R not in D.values()
        if d:
            assert R == i | P | J | (T ^ H[A])
        out.add(R)
    target = optimum(s, r, d)
    if equality:
        assert len(out) == target
    else:
        assert len(out) == len({H[A] for A in range(1, T)})
        assert len(set(H)) == len(out)+1
        assert len(out) >= target
    return len(tab)


if __name__ == "__main__":
    n = total = 0
    for s, c in product(range(2, 6), range(1, 3)):
        if s+c > 6:
            continue
        for r in range(1, s+1):
            for d in range(min(5, s+2)):
                H = sharp((1 << s)-1, (1 << r)-1, d)
                total += verify(s, c, r, d, H, True)
                n += 1
    print("Sharp examples", n, "inputs", total)
    n = fixed = profiles = total = 0
    for H in contractions(3):
        n += 1
        if H[-1] != 7 or H == tuple(range(8)):
            continue
        fixed += 1
        loss = max((A ^ H[A]).bit_count() for A in range(8))
        for d in range(loss, 3):
            total += verify(3, d, 3, d, H, False)
            profiles += 1
    print("Three labels", n, "contractions,", fixed, "nonidentity fixing top")
    print("Embeddings", profiles, "inputs", total)
    verify(3, 1, 3, 1, sharp(7, 7, 1), True, bad=True)
    print("Wrong host on a mixed input forces a full value at rank six")
