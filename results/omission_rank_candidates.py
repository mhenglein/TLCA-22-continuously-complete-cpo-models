"""Small direct controls for the example with no large candidate."""
from functools import cache
from itertools import combinations
from math import comb

def low_candidates(k):
    W = range(k)
    bit = lambda i,j: 1 << (i*k+j)
    Y = [bit(i,i) for i in W]
    C = [sum(bit(i,j) for j in W) for i in W]
    V = sum(C)
    X = {(i,j):Y[i]|bit(i,j) for i in W for j in W if i!=j}
    B = {(i,j):X[i,j]|X[j,i] for i,j in combinations(W,2)}
    D = {J:sum(C[i] for i in J) for a in range(3,k+1) for J in combinations(W,a)}
    R = set(Y+C) | set(B.values()) | set(X.values()) | set(D.values())
    assert len(R)==(1<<k)-1+k*k

    def output(S):
        J = tuple(i for i in W if not S & C[i])
        if S.bit_count() < k-1:
            return B[J] if len(J)==2 else D[J]
        if len(J) < k-1:
            return Y[J[0]]
        h, = set(W)-set(J)
        i = (h+1)%k
        j = ((C[h]^S).bit_length()-1)%k
        return C[i] if i==j else X[i,j]
    image = set()
    rows = 0
    for s in range(k):
        for T in combinations(range(k*k),s):
            S = sum(1<<x for x in T)
            out = output(S)
            assert out and not out&S
            assert all(not out & ~output(S^(1<<x)) for x in T)
            image.add(out)
            rows += 1
    assert image == R
    assert rows == sum(comb(k*k,a) for a in range(k))
    up = {x:{z for z in R if not x&~z} for x in R}
    assert all(len(up[x])==(1<<(k-1))+k for x in Y)
    assert max(len(up[x]) for x in R-set(Y))==(1<<(k-1))-k+3

    @cache
    def rank_test(M):
        def all_flags(s):
            return [f for f in combinations(sorted(M),s)
                    if all(not x&~z for x,z in zip(f,f[1:]))]
        def rank(a,b):
            ix = {f:i for i,f in enumerate(b)}
            basis = {}
            for f in a:
                z = sum(1<<ix[f[:j]+f[j+1:]] for j in range(len(f)))
                while z:
                    i = z.bit_length()
                    if i not in basis:
                        basis[i]=z
                        break
                    z ^= basis[i]
            return len(basis)
        m = all_flags(k-2)
        return len(m)-rank(m,all_flags(k-3))-rank(all_flags(k-1),m)

    # Check every relevant T for each high row, a common witness for each X,
    # and the missing dimension in all remaining strict upper intervals.
    for y in Y:
        labels = [1<<i for i in range(k*k) if 1<<i!=y]
        for T in combinations(labels,k-1):
            t = sum(T)
            M = frozenset(a for a in up[y]-{y} if t&~a)
            assert rank_test(M)==0
    for (i,j),x in X.items():
        t = sum(Y)^Y[i]
        M = frozenset(a for a in up[x]-{x} if t&~a)
        assert rank_test(M)==1
    for x in R-set(Y)-set(X.values()):
        assert not any(all(not a&~b for a,b in zip(f,f[1:]))
                       for f in combinations(sorted(up[x]-{x,V}),k-2))
    print(k, k*k, rows, len(image), len(X), len(up[X[0,1]]), len(up[Y[0]]), rank_test.cache_info().currsize)

assert __debug__
print("k labels inputs outputs candidates candidate-size high-size tested-posets")
low_candidates(4)
low_candidates(5)
"""Compressed assignment checks and direct open-interval homology for small products."""
from collections import Counter
from itertools import combinations, product
from math import comb


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def rank_mod2(vectors):
    base = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in base:
                base[i] = v
                break
            v ^= base[i]
    return len(base)


def betti(open_rows, j, successors, predecessors):
    # Remove beat points first, so boundary matrices stay small.
    # Each such vertex has a conical link.
    again = True
    while again:
        again = False
        for y in sorted(open_rows, key=int.bit_count):
            low = predecessors[y] & open_rows
            high = successors[y] & open_rows
            if low:
                z = max(low, key=int.bit_count)
                if low - {z} <= predecessors[z]:
                    open_rows.remove(y)
                    again = True
                    continue
            if high:
                z = min(high, key=int.bit_count)
                if high - {z} <= successors[z]:
                    open_rows.remove(y)
                    again = True
    if len(open_rows) < j+1:
        return 0

    # Generate only flags with at least j vertices.  j>=3 here.
    flags = [[], [], []]

    def extend(prefix, available):
        if len(prefix) >= j:
            flags[len(prefix) - j].append(prefix)
        if len(prefix) < j + 2:
            for y in available:
                extend(prefix + (y,), successors[y] & available)
    extend((), open_rows)
    dim = len(flags[1])
    assert max(map(len, flags)) <= 30000
    for low, high in zip(flags, flags[1:]):
        idx = {f: i for i, f in enumerate(low)}
        dim -= rank_mod2(sum(1 << idx[f[:i] + f[i+1:]] for i in range(len(f)))
                         for f in high)
    return dim


# Local 0, X0,X1,X2, C, B0,B1,B2, D01,D02,D12, 1
edges = [(0, 1+i) for i in range(3)]
edges += [(1+i, 4) for i in range(3)] + [(1+i, 5+i) for i in range(3)]
for n, p in enumerate(combinations(range(3), 2)):
    edges.extend([(4, 8+n), (8+n, 11)])
    edges.extend((5+i, 8+n) for i in p)
pred = [{s} for s in range(12)]
for i, j in sorted(edges):
    pred[j] |= pred[i]
mark = [0, 0, 0, 0, 0, 1, 2, 4, 3, 5, 6, 7]
anchor = [0, 5, 6, 8, 7, 9, 10, 11]


def check(k):
    l, b = divmod(k, 3)
    blocks = list(range(l+b))
    width = 4*k
    classes = [((1 << width) - 1) << (width*i) for i in range(k)]
    plain = [q & (q << (11*l+b)) for q in classes]
    top = sum(classes)
    markers = [1 << ((g+1)*11-1 if g < l else 11*l + g-l) for g in blocks]

    def act(t):
        return sum(mark[t[g]] << (3*g) for g in range(l)) + sum(
            t[l+h] << (3*l+h) for h in range(b))

    def row(t):
        m = sum(1 << (g*11+s-1) for g in range(l) for s in pred[t[g]] if s)
        m += sum(markers[g] for g in range(l,l+b) if t[g])
        return sum(plain[i] | (m << (width*i)) for i in range(k)
                   if (act(t) >> i) & 1)

    def state_le(s, t):
        return all(s[g] in pred[t[g]] if g < l else s[g] <= t[g] for g in blocks)

    def expected(t):
        return act(t).bit_count() == 1 and all(
            1 <= s <= 3 or 5 <= s <= 7 for s in t[:l])

    Q = {t: row(t) for t in product(*([range(12)]*l+[range(2)]*b)) if act(t)}
    assert len(set(Q.values())) == len(Q) and top in Q.values()
    for s, x in Q.items():
        assert all(state_le(s, t) == (x & ~y == 0) for t, y in Q.items())

    # Test the ordinary rule on all nonempty unhit-class patterns, then
    # every exceptional input and each of its immediate predecessors.
    W = (1 << k) - 1
    ordinary = {}
    for J in range(1, W+1):
        s = tuple(anchor[(J >> (3*g)) & 7] for g in range(l))
        s += tuple((J >> (3*l+h)) & 1 for h in range(b))
        ordinary[J] = Q[s]
        assert act(s) == J and ordinary[J]
        assert all(ordinary[J] & classes[i] == 0 for i in range(k) if not (J >> i) & 1)
        assert all(ordinary[J ^ a] & ~ordinary[J] == 0 for a in bits(J) if J != a)
    assert ordinary[W] == top
    streams = [combinations(bits(q), k-1) for q in classes]
    assigned = {top}
    exceptions = set()
    for x in Q.values():
        if x == top:
            continue
        i = next(i for i in range(k) if x & ~ordinary[W ^ (1 << i)] == 0)
        S = sum(next(streams[i]))
        assert S not in exceptions and S.bit_count() == k-1 and not (S & x)
        exceptions.add(S)
        assigned.add(x)
        for a in bits(S):
            J = sum(1 << i for i in range(k) if not (S ^ a) & classes[i])
            assert x & ~ordinary[J] == 0
    assert assigned == set(Q.values()) and comb(width, k-1) > len(Q)
    assert all(sum((p & y) == p for y in assigned) >= 2**(k-1) for p in plain)
    successors = {x: {y for y in assigned if x != y and x & ~y == 0} for x in assigned}
    predecessors = {x: {y for y in assigned if x != y and y & ~x == 0} for x in assigned}
    height = {}
    for y in sorted(assigned, key=int.bit_count):
        height[y] = max((height[x]+1 for x in predecessors[y]), default=0)
    tests = positive = 0
    counts = Counter()
    for s, x in Q.items():
        hit = []
        for z in successors[x]:
            if height[z] - height[x] < k-1:
                continue
            tests += 1
            dim = betti(successors[x] & predecessors[z], k-3, successors, predecessors)
            if dim:
                hit.append((z, dim))
                positive += 1
        if not expected(s):
            assert not hit
            continue
        assert hit == [(top, 1)]
        i = act(s).bit_length() - 1
        T = sum(m << (width*i) for m in markers) & ~x
        for a in bits(top & ~(T | x)):
            if T.bit_count() == k-1:
                break
            T |= a
        assert T.bit_count() == k-1 and not T & x
        assert {y for y in successors[x] if T & ~y == 0} == {top}
        counts[1+len(successors[x])] += 1
    assert max(counts) == 4 * 7**(l-1) * 2**b
    print(f'k={k} Q={len(Q)} ordinary={W} exceptions={len(exceptions)} '
          f'intervals={tests} positive={positive} '
          f'candidate_intervals={dict(sorted(counts.items()))} target={2**(k-1)}', flush=True)


if __name__ == '__main__':
    for k in [6, 7, 8]:
        check(k)

def boundary_example():
    # A separate finite instance, t=2 and u=3 rather than the asymptotic t(k).
    k = 18
    width = 4*k
    m = k * width
    ell = k//3
    W = (1<<k)-1
    labels = range(m)
    # In a class take 17 groups of four and choose one label from each.
    # Two independent binary linear codes, with nonzero distinct check columns.
    cols = list(range(1,k))
    data = [j for j in cols if j & (j-1)]
    assert len(data) == 12 and len(set(cols)) == len(cols) and 0 not in cols
    assert 12**ell + m + comb(m,2) < 1<<(2*len(data))

    def code(c):
        word = {j: (c>>i)&1 for i,j in enumerate(data)}
        parity = 0
        for j in data:
            if word[j]:
                parity ^= j
        for j in cols:
            if j not in word:
                word[j] = int(bool(parity & j))
        syndrome = 0
        for j in cols:
            if word[j]:
                syndrome ^= j
        assert not syndrome
        return word

    def address(x,j):
        a,b = code(x & 4095),code(x>>12)
        return sum(1 << (width*j + 4*(i-1) + a[i]+2*b[i]) for i in cols)

    def dependent(x):
        c,a = divmod(x,width)
        return {c//3} | ({a//11} if a<11*ell else set())

    @cache
    def ordinary(J):
        signature = sum(1<<(11*g+i-1) for g in range(ell)
                        for i in pred[anchor[(J>>(3*g))&7]] if i)
        plain = (1<<width)-(1<<(11*ell))
        return sum((signature|plain) << (width*i) for i in range(k) if J>>i & 1)

    seen = []
    for x in labels:
        j,b = [3*g for g in range(ell) if g not in dependent(x)][:2]
        F = address(x,j)
        assert F.bit_count()==k-1 and all((F^G).bit_count()>=6 for G in seen)
        seen.append(F)
        assert not F & (1<<x)
        common = (1<<m)-1
        for a,r in enumerate(bits(F)):
            z = width*b + width - 1 - a%2
            out = (1<<x) | (1<<z)
            assert not out & ~ordinary(W^(1<<j)) and not out & (F^r)
            common &= out
            # Each outside insertion is covered by its class. The chosen
            # singleton is in a different class, hence absent from the input.
            for c in range(k):
                w = z if c//3 in dependent(x) else x
                assert (1<<w) & out and w//width not in (c,j)
                assert (1<<w) & ordinary(W & ~(1<<j) & ~(1<<c))
        assert common == 1<<x
    print('boundary control',k,m,len(seen),'singleton addresses',
          m*(k-1)*k,'insertion classes',1<<(2*len(data)),'codes per class')

boundary_example()
