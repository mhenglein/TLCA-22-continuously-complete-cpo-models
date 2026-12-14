"""Exact checks for C031. Python 3.12 standard library. No sampling."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

from chain_control import contractions


def log_bounds(x):
    """Sum the first 20 odd terms and bound the tail by a geometric series."""
    z = Q(x-1, x+1)
    s = 2*sum(z**i/i for i in range(1, 40, 2))
    err = 2*abs(z)**41/(41*(1-z*z))
    return s-err, s+err


def constants():
    l2, h2 = log_bounds(2)
    half = Q(1, 2)
    total = 0
    for x, left, right, p, M, cap in (
            (Q(2, 5), 0, half, Q(3394, 10000), Q(10454, 10000), Q(1383, 1000)),
            (Q(4, 5), half, 1, Q(3048, 10000), Q(10028, 10000), Q(1116, 1000))):
        # f(x) = [ln(1+x) + x ln(1+1/x)] / (2 ln 2).
        a, b = log_bounds(1+x)
        c, e = log_bounds(1+1/x)
        flo, fhi = (a+x*c)/(2*h2), (b+x*e)/(2*l2)
        alo, ahi = x*c/(b+x*e), x*e/(a+x*c)
        fmin, fmax, amin, amax = ((60418, 60419, 59827, 59828)
                                   if x == Q(2, 5) else (89196, 89197, 52464, 52465))
        assert fmin < 100000*flo <= 100000*fhi < fmax
        assert amin < 100000*alo <= 100000*ahi < amax
        fhi, alo, ahi = Q(fmax, 100000), Q(amin, 100000), Q(amax, 100000)
        # p < 1 - 2^(-alpha), M > f(x) x^(-alpha).
        assert log_bounds(1-p)[0]+alo*l2 > 0
        assert log_bounds(M/fhi)[0]+ahi*log_bounds(x)[0] > 0
        ratio = (p+(half-p)*right)/(p+(half-p)*left)
        assert M*log_bounds(ratio)[1] < cap*(half-p)
        total += cap
        print("Tangent", x, "lower bias", p, "upper multiplier", M,
              "integral below", cap)
    assert total == Q(2499, 1000) < Q(5, 2)
    print("Total strictly below", total)


def cube_counts():
    # Product of fibre sizes to their own powers is 2^(2^m H(X|Y)).
    for m in range(1, 5):
        seen = [0]*(m+1)
        maps = 0
        for H in contractions(m):
            maps += 1
            d = max((x & ~y).bit_count() for x, y in enumerate(H))
            assert all(not y & ~x for x, y in enumerate(H))
            assert all(y & ~H[x | (1 << i)] == 0
                       for x, y in enumerate(H) for i in range(m))
            fibres = Counter(H)
            numerator = prod(n**n for n in fibres.values())
            assert numerator <= 2**(2*d*2**m)
            if numerator > 2**(d*2**m):
                seen[d] += 1
        assert maps == [0, 2, 9, 216, 160000][m]
        print(m, "labels,", maps, "maps. Defect > d by loss", seen)


def coupled():
    # Three labels. Each past coordinate has four equiprobable states:
    # exposed zero, exposed one, and two copies of unexposed.
    # Each suffix independently selects that label with probability 1/4.
    m = 3
    atoms = list(product(range(4), repeat=m))
    size = len(atoms)
    outcomes = []
    for w in atoms:
        outcomes.append([sum(1 << j for j, b in enumerate(w)
                             if b == 1 or b >= 2 and z[j] == 0) for z in atoms])
    # Verify independence by the common weighted law on rows.
    rows = Counter(x for row in outcomes for x in row)
    for x in range(1 << m):
        assert rows[x]*8**m == 3**x.bit_count()*5**(m-x.bit_count())*size**2
    histogram = Counter(tuple(row) for row in outcomes)
    observations = 0
    for H in contractions(m):
        d = max(x.bit_count() for x, y in enumerate(H) if y == 0)
        one = 0
        for j in range(m):
            i = 1 << j
            local = 0
            for sample, weight in histogram.items():
                distribution = Counter(sample)
                single = sum(n for x, n in distribution.items() if not H[x | i] & i)
                pairs = sum(n*t for x, n in distribution.items()
                            for y, t in distribution.items() if not H[x | y | i] & i)
                assert pairs <= single**2
                local += weight*single
                observations += weight
            actual = sum(n for x, n in rows.items() if x & i and not H[x] & i)
            assert 3*local == 8*actual
            one += local
        assert 3*one <= 8*size**2*d
    print("Two copies:", observations, "conditional tests with multiplicity.",
          "All one-copy marginal identities and aggregate bounds passed.")
    # For the AND of two bits, force bit 0. Loss occurs if bit 1 is absent.
    # Reusing a suffix has joint loss 3/4, exceeding (3/4)^2.
    # The wrong fair marginal also fails at the mixed density 3/8.
    AND = [0, 0, 0, 3]
    sample = [0, 0, 0, 2]
    single = sum(not AND[x | 1] & 1 for x in sample)
    repeated = sum(not AND[x | x | 1] & 1 for x in sample for _ in sample)
    assert repeated == 12 > single*single == 9
    forced = sum(n for x, n in rows.items() if not AND[(x & 3) | 1] & 1)
    actual = sum(n for x, n in rows.items() if x & 1 and not AND[x & 3] & 1)
    assert 3*forced == 8*actual and forced != 2*actual
    broken = [0, 1, 2, 2]
    once = sum(not broken[x | 1] & 1 for x in sample)
    twice = sum(not broken[x | y | 1] & 1 for x in sample for y in sample)
    assert twice == 7 > once**2 == 1
    print("Rejected shared suffix, wrong marginal and nonmonotone map.")


def mean_loss():
    # Two-point ground set. Only the full input gives a nonempty output.
    both = [0, 0, 0, 3]
    assert [sum((x & ~y).bit_count() for x, y in enumerate(both)
                if x.bit_count() == j) for j in range(3)] == [0, 2, 0]
    assert sorted(Counter(both).values()) == [1, 3]
    lo, hi = log_bounds(3)
    assert Q(3, 2)*lo/log_bounds(2)[1] > Q(2377, 1000)
    assert Q(3, 2)*hi/log_bounds(2)[0] < Q(2378, 1000)
    print("Two-label AND: information loss / peak mean deletions in (2.377, 2.378).")


def block_lists():
    # For every block B and s<=d take the candidate law indexed by
    # the first s labels of B. Count inverse images directly.
    cases = 0
    samples = 0
    for m, d in [(4, 1), (6, 2), (9, 3), (10, 4)]:
        for block in combinations(range(m), 2*d):
            B = sum(1 << i for i in block)
            first = sum(1 << i for i in block[:d])
            table = []
            for x in range(1 << m):
                u = x & B
                for _ in range(d):
                    u &= u-1
                table.append((x & ~B) | u)
            assert all(not y & ~x and (x ^ y).bit_count() <= d
                       for x, y in enumerate(table))
            assert all(y & ~table[x | (1 << j)] == 0
                       for x, y in enumerate(table) for j in range(m))
            assert set(table) == {x for x in range(1 << m) if not x & first}
            for s in range(d+1):
                chosen = sum(1 << i for i in block[:s])
                law = Counter(y for x, y in enumerate(table) if x & chosen == chosen)
                size = 2**(m-s)
                assert sum(law.values()) == size
                # Output entropy >= m-2d+s, equality to m-d for s=d.
                assert prod(n**n for n in law.values()) <= 2**((2*d-2*s)*size)
                assert (len(law) == 2**(m-d) and len(set(law.values())) == 1) == (s == d)
                cases += 1
                samples += size
    print("Ordered blocks:", cases, "laws chosen after seeing a block,",
          samples, "inputs. All support, loss and entropy bounds passed.")
    # Independently test the light-prefix inequality for every heavy pattern.
    count = 0
    for d in range(1, 7):
        for h in range(d+1):
            r = 2*d-h
            for j in range(h+1):
                for heavy in combinations(range(r), j):
                    mask = sum(1 << i for i in heavy)
                    for x in range(1 << r):
                        assert 2*max(0, x.bit_count()-d) <= abs(
                            2*(x & ~mask).bit_count()-(r-j))
                        count += 1
    print("Light-prefix pointwise checks:", count)


def ordered():
    for d in [1, 2, 8, 32, 128]:
        m = 4*d
        counts = [(sum(comb(m, j) for j in range(d+1)), 1)]
        counts += [(comb(i-1, d), 2**(m-i)) for i in range(d+1, m+1)]
        assert sum(n*f for n, f in counts) == 2**m
        assert sum(f for _, f in counts) == 2**(m-d)
        if m <= 8:
            fibres = Counter()
            for x in range(1 << m):
                y = x
                for _ in range(d):
                    y &= y-1
                fibres[y] += 1
            assert Counter(fibres.values()) == sum(
                (Counter({n: f}) for n, f in counts), Counter())
        # Use floor log2(n), keeping a rational lower bound.
        lower = sum(n*f*(n.bit_length()-1) for n, f in counts)
        print("Delete first", d, "on", m, "labels, defect/d at least",
              1000*lower // (d*2**m), "thousandths.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    constants()
    coupled()
    mean_loss()
    ordered()
    block_lists()
    cube_counts()
