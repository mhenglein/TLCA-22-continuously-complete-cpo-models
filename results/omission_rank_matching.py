"""Check trace recovery and the rational bounds in the disjoint witness proof."""
from fractions import Fraction as Q
from itertools import product
from math import factorial


def subs(x):
    full = x
    while x:
        yield x
        x = (x-1) & full
    yield 0


def check_constants():
    alpha, A, B, c, r = map(Q, (".462",".7722",".336",".31325",".616"))
    lam = Q(9, 2)
    for x, den in [(Q(".62"),1-alpha),(A,alpha)]:
        assert sum(x**i/factorial(i) for i in range(10)) * den > 1
    assert (alpha+1/alpha)/2 - 1 > c
    assert 2*sum(Q(1,3)**(2*j+1)/(2*j+1) for j in range(5)) > Q(".693")
    assert (lam*A+B)/(lam+1) < Q(".693")
    assert 1/(2*Q(".675")*(1-Q(".675"))) <= Q("2.28")
    assert 2+4*Q(".15")**2/(3*(1-4*Q(".15")**2)) <= Q("2.033")
    K=Q(".8345")
    assert Q("2.033")*Q(".6")**2+lam*Q("2.28")*Q(".1")**2 == Q(".83448") < K
    u=B*(2*r-r*r-Q(".5"))/(2*r)
    v=B*Q(".6")/(2*r)
    J=Q("1.4")*(1+c)
    a=A/2
    b=K+Q(".6")*A
    t=Q("12.6")*c
    P=[u,-a,v+u*J,-(b+J*a-t/2),v*J,-(J*b-Q(".6")*t)]
    assert P == [Q(33051,343750),Q("-.3861"),Q(".3404099376"),Q("-.034209155"),Q(330939,1100000),Q("-.017936961")]
    assert 2*P[2]+6*P[3]/2+20*P[5]/8>Q(".53")
    x=Q(".445")
    assert sum(z*x**i for i,z in enumerate(P)) > Q(".00021")
    assert Q("-.001") < sum(i*z*x**(i-1) for i,z in enumerate(P)) < 0
    assert Q(".00021") - Q(".001")*(Q(".5")-x) > 0
    assert K/16+Q(".65")*(A-t/(4+J)) < Q(".115")
    assert u+v/4 > Q(".137")
    print('PASS exact inequalities. Upper cost', (lam*A+B)/(lam+1), '< 0.693 < ln 2')


def check_stages(h):
    # All nested pairs of coordinate sets, all requirements on the outer
    # bits and on the newly revealed bits, with or without a marked bit.
    full = len(h)-1
    checks = 0
    for t in subs(full):
        for s in subs(t):
            fresh = t ^ s
            if not fresh:
                continue
            bad = sum(bool(x & fresh & ~h[x]) for x in subs(full))
            for force in subs(full ^ t):
                outside = [z for z in subs(full ^ t) if not force & ~z]
                for mark in [0] + [i for i in (1, 2, 4) if i & fresh]:
                    choices = [y for y in subs(fresh) if not mark & ~y]
                    # Count all traces on t at each fixed outside input.
                    big = losses = 0
                    small = {y: 0 for y in choices}
                    for z in outside:
                        seen = set()
                        for y in choices:
                            vals = [h[x | y | z] for x in subs(s)]
                            small[y] += len({v & s for v in vals})
                            losses += sum(bool(y & ~v) for v in vals)
                            seen.update(v & t for v in vals if not mark & ~v)
                        big += len(seen)
                    # Exact discard, and its probability bound after forcing
                    # outside bits. Restricting to a mark costs at most two.
                    assert big >= sum(small.values()) - losses
                    assert losses * (1 << force.bit_count()) <= bad
                    baseline = min(small.values())
                    for w in subs(fresh):
                        valid = [y for y in choices if not w & ~y]
                        assert len(choices) == len(valid) << (w & ~mark).bit_count()
                        assert big + losses >= (len(choices)-len(valid))*baseline + sum(
                            small[y] for y in valid)
                        checks += 1
    return checks


def check_recovery():
    # Each bit may survive by any increasing Boolean function of the others.
    n = 3
    cube = list(range(1 << n))
    sets = []
    for i in (1, 2, 4):
        xs = [x for x in cube if x & i]
        sets.append([{x for j, x in enumerate(xs) if mask >> j & 1}
                     for mask in range(1 << len(xs))])
    choices = [[s for s in family
                if all(y in s for x in s for y in cube if not x & ~y)]
               for family in sets]
    tables = tests = eligible = rows = stages = 0
    for triggers in product(*choices):
        h = [sum(1 << j for j, s in enumerate(triggers) if x in s) for x in cube]
        tables += 1
        stages += check_stages(h)
        for p, active in product(cube, repeat=2):
            tests += 1
            previous = set()
            for x in cube:
                lost = x ^ h[x]
                r = p & ~h[x | p]
                required = (lost & ~r) | (r & ~x)
                assert required.bit_count() == (lost.bit_count()+r.bit_count()
                                                - 2*(x & r).bit_count())
                if required & ~active:
                    continue
                eligible += 1
                lo = h[x] | (x & active)
                for z in subs(x ^ lo):
                    y = lo | z
                    # Reconstruct from y and the parameters only.
                    guessed = p & ~h[y | p]
                    recovered = y | (guessed & ~active)
                    assert x == recovered and y not in previous
                    previous.add(y)
                    rows += 1
    assert tables == 216
    print(f"Nested projections with conditional counts. Checks {stages}.")
    print(f"Three labels. Maps {tables}, tests {tests}, "
          f"eligible inputs {eligible}, possible rows {rows}.")


if __name__ == "__main__":
    check_constants()
    check_recovery()
