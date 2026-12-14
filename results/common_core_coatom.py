"""C029 coatom witnesses and partner deletions. No enumeration of assignments."""
from common_core_control import bits, first, subsets


def check(d, s):
    k = s+d+2
    U = (1 << (k-2))-1
    z, i = 1 << (k-2), 1 << (k-1)
    P = ((1 << d)-1) << k
    V = (1 << (k+2*d))-1
    O = V ^ (P | i)
    partners, ordinary = list(bits(P)), list(bits(O))

    def after(order, n, size):
        return sum(order[(n+j) % len(order)] for j in range(1, size+1))

    beats = {p: after(partners, j, 2) for j, p in enumerate(partners)}
    for j, p in enumerate(partners):
        for q in partners[j+1:]:
            if not beats[q] & p:
                beats[p] |= q
    assert all(bool(beats[p] & q) != bool(beats[q] & p)
               for p in partners for q in partners if p != q)

    def insert(part):
        if not part:
            return P
        value = 0
        for p in bits(part):
            value |= beats[p]
        return value

    # At a maximal input without i, recover a deleted partner. This test
    # includes the singleton pattern, where every partner is inserted.
    for part in subsets(P):
        if part:
            assert any(insert(part ^ p) & p for p in bits(part))

    cases = {p: first(U, k-3) | after(partners, j, 2)
             for j, p in enumerate(partners)}
    cases.update({x: P | after(ordinary, j, s+1)
                  for j, x in enumerate(ordinary)})
    cases[i] = P | first(O, s) | ordinary[s+1]
    assert sum(cases) == V and len(set(cases.values())) == V.bit_count()
    examined = 0
    for x, W in cases.items():
        assert not W & (x | i) and W.bit_count() == k-1
        assert W & U != U and (W & P).bit_count() >= 2
        # With i absent and U incomplete, the original value is the input.
        # All immediate subsets contain a partner. Thus only the modified
        # partner rule can fire on them. Compare before enlarging the value.
        old = W
        for y in bits(W):
            S = W ^ y
            assert S & P and not S & i and S & U != U
            old |= insert(S & P)
            examined += 1
        assert W & ~old == old & ~(V ^ x) == 0
        if x & P:
            # The earlier rule would insert all of P and prevent this choice.
            assert (W | P) & x
    print("d", d, "s", s, "k", k, "partner patterns", (1 << d)-1,
          "distinct coatom witnesses", len(cases), "predecessors", examined,
          "old rule obstructs", d)


if __name__ == "__main__":
    for budget in (7, 8, 9, 12):
        for size in (budget+1, budget+2, 2*budget+3):
            check(budget, size)
