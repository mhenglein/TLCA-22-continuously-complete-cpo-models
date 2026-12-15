"""Exact comparison for notes/2026-12-15-a040-123.md. Python 3.12.4."""
from fractions import Fraction as F
from functools import cache
from math import comb, lcm

from a040_overnight_117 import prices
from a040_overnight_119 import extend, rates
from a040_overnight_matching import limit
from a040_overnight_liftprices import projected, frontier


# Entries in hundred-thousandths. For each m, lambda, beta, mu[q][c],
# then a list of local certificates (X,Y,Z,P,A,T).
WEIGHTS = {
    14: (8426, 606, {
        4: {1: 23820},
        5: {1: 18964, 2: 18964},
        6: {1: 7141, 2: 7134},
    }, (
        (-75359, 16853, 39884, 0, 0, 0),
        (-54674, 46702, 31111, 0, 0, 0),
    )),
    15: (5553, 0, {
        3: {1: 16883},
        4: {1: 45042},
        5: {1: 39412, 2: 30958},
        6: {1: 30754, 2: 29372},
        7: {1: 24137, 2: 15254, 3: 10170},
        8: {1: 5846},
    }, (
        (-67932, 20698, 32215, 0, 1147, 0),
        (-60791, -17399, 35181, 0, 0, 0),
        (-500000, 22889, 28146, 0, 0, 10428),
        (-63111, 8007, 30160, 0, 0, 0),
        (-106968, -53819, 56432, 0, 0, 0),
    )),
    16: (2322, 21017, {
        4: {1: 34578},
        5: {1: 48218, 2: 53548},
        6: {1: 55582, 2: 55582},
        7: {1: 55340, 2: 48190, 3: 36217},
        8: {1: 42531, 2: 28524, 3: 12880},
        9: {1: 22057, 2: 10115},
    }, (
        (-67724, 11462, 24072, 0, 2651, 0),
        (-78078, -83079, 48485, 0, 0, 249486),
        (-105913, -47578, 30473, 0, 8614, 0),
        (-50729, 12915, 24273, 0, 0, 0),
    )),
    17: (1324, 37698, {
        4: {1: 51718},
        5: {1: 59358, 2: 47823},
        6: {1: 59064, 2: 50597},
        7: {1: 58365, 2: 56293, 3: 45936},
        8: {1: 51597, 2: 41871, 3: 28150},
        9: {1: 36809, 2: 20814, 3: 14978},
        10: {1: 10679, 2: 4814},
        11: {1: 6655},
    }, (
        (-65538, 5297, 20238, 1324, 1650, 0),
        (-69063, 5288, 35165, 0, 0, 2644),
        (-51965, 8189, 20238, 0, 0, 1081),
        (-77120, -36980, 23705, 0, 0, 0),
        (-66905, 7932, 34718, 0, 0, 0),
        (-72576, -3740, 23611, 0, 8119, 0),
        (-500000, -16538, 24249, 0, 8397, 0),
    )),
    18: (1221, 27076, {
        4: {1: 31053},
        5: {1: 45189, 2: 40586},
        6: {1: 52092, 2: 46665},
        7: {1: 53470, 2: 52395, 3: 47017},
        8: {1: 58696, 2: 56200, 3: 48715},
        9: {1: 54517, 2: 47335, 3: 30578, 4: 27595},
        10: {1: 44346, 2: 31982, 3: 14668},
        11: {1: 9549, 2: 243},
    }, (
        (-67874, 4885, 19726, 4885, 3735, 0),
        (-59535, 8549, 18149, 0, 0, 0),
        (-81298, -73990, 25789, 0, 0, 0),
        (-67107, -28005, 19412, 34724, 0, 0),
        (-68215, 3337, 28394, 0, 0, 0),
        (500000, 2443, 18334, 6106, 4043, 0),
        (-78920, -100643, 45242, 0, 0, 0),
        (-60531, -8649, 18837, 17198, 0, 0),
        (-65576, -30689, 23212, 0, 6158, 0),
        (-62677, 2443, 18468, 6106, 3849, 0),
        (-500000, 4851, 20636, 0, 11488, 0),
        (-49835, 8549, 17359, 0, 7137, 0),
        (-71221, -49267, 23636, 0, 0, 0),
    )),
    19: (391, 23535, {
        4: {1: 21198},
        5: {1: 36080, 2: 36519},
        6: {1: 43298, 2: 43298},
        7: {1: 51406, 2: 50092, 3: 48836},
        8: {1: 58201, 2: 58201, 3: 58201},
        9: {1: 61213, 2: 59402, 3: 55176, 4: 44451},
        10: {1: 57742, 2: 52543, 3: 42145, 4: 27077},
        11: {1: 49916, 2: 41037, 3: 28846, 4: 7242},
        12: {1: 8369, 2: 3422},
        13: {1: 4172},
    }, (
        (-63817, -10751, 16964, 13883, 3448, 0),
        (-65859, 0, 31872, 0, 0, 0),
        (-70787, -30163, 17970, 30163, 6655, 0),
        (-58482, 0, 16964, 0, 99, 0),
        (500000, -11342, 16964, 14474, 6822, 0),
        (-77580, -59520, 23218, 0, 0, 0),
        (-67480, -21938, 20367, 0, 7342, 0),
        (-65037, -18369, 20255, 0, 7727, 0),
        (-68193, -52010, 21538, 0, 0, 0),
    )),
    20: (1226, 16072, {
        4: {1: 29043},
        5: {1: 34557, 2: 33592},
        6: {1: 38939, 2: 35299},
        7: {1: 46517, 2: 43998, 3: 36078},
        8: {1: 48537, 2: 48537, 3: 48537},
        9: {1: 52427, 2: 51875, 3: 50588, 4: 44154},
        10: {1: 50465, 2: 47052, 3: 40226, 4: 32647},
        11: {1: 43537, 2: 36608, 3: 24137, 4: 14261},
        12: {1: 23774, 2: 18708, 3: 10380},
        13: {1: 4800, 2: 2385},
    }, (
        (-63984, -14967, 16722, 24778, 0, 0),
        (-55714, 9453, 14815, 0, 1077, 0),
        (-73864, -72766, 22400, 0, 0, 0),
        (-61823, -1571, 16242, 12609, 6520, 0),
        (-79853, 6132, 37000, 0, 0, 0),
        (-62672, -13937, 18917, 0, 6305, 0),
        (-63953, 4906, 23735, 1226, 0, 0),
    )),
}

SCALE = 100000
BASE = lcm(*range(1, 21))**3


def integer(x):
    assert x.denominator == 1
    return x.numerator


def position_cost(m, q, size):
    return m*(1-F(size-q, m-5)-F(int(q == 2), m-3))/q


def components(m, r, e):
    """Position terms common to all profiles at m,r,e, scaled by SCALE*BASE."""
    lam, beta, mu, bank = WEIGHTS[m]
    assert min(lam, beta) >= 0
    assert all(v >= 0 for row in mu.values() for v in row.values())
    b = m+1-r
    H = e+1
    pair = F(1, H//2)+F(1, (H+1)//2)
    for q in range(2, b+1):
        for u in range(q):
            g, k = int(u > 0), q-1-u
            for h in range(k//2+1):
                c = h+g
                factor = mu.get(q, {}).get(c, 0)
                low = h*pair+F(k-2*h, e-1)
                for V in {low, F(k, 2)}:
                    W = k*g+(k+1-g)*V-F(m-3, m-2)*u*(u-1)
                    common = lam*W+beta*low+factor*(2*g-u-F(2*c, q))
                    for s in {q, b}:
                        cost = integer(BASE*(SCALE*position_cost(m, q, s)+common))
                        yield cost, u, k, integer(BASE*V), integer(BASE*(V-low)), h, b-s


def reduced(rows, vector):
    X, Y, Z, P, A, T = vector
    assert min(Z, P, A, T) >= 0
    bounds = {}
    for cost, u, k, V, gain, h, delta in rows:
        v = cost+BASE*(A*h-X*u-Z*delta)-Y*V
        if not u:
            v -= P*gain+T*V
        if (u, k) not in bounds or v < bounds[u, k]:
            bounds[u, k] = v
    return [(u, k, v) for (u, k), v in bounds.items()]


def isolated(r, e, G):
    if e == r:
        assert G == e
        return 0, F(0), F(0)
    a, b = divmod(e-G, e-r)
    count = (e-r)*comb(a, 2)+a*b
    f, H = e-r+1, e+1
    gain = F(0)
    if 2*f <= H:
        gain = F(1, f)+F(1, H-f)-F(1, H//2)-F(1, (H+1)//2)
    return count, count*f*gain, count*max(F(0), 1-F(f, 6))


def central(m, r, e):
    lam, beta, _, bank = WEIGHTS[m]
    rows = list(components(m, r, e))
    tables = [(v, reduced(rows, v)) for v in bank]
    start = 1+2*m+m*projected(m, r)
    for G in range(e if r == e else 0, e+1):
        count, gain, reverse = isolated(r, e, G)
        min_k = e-G-1 if e == r+1 else 0
        for d in range(max(count, 0 if G else m-1), m-G):
            cases = frontier(122, m, r, e, G, d)
            if not cases:
                continue
            n = m-1-d
            cost = start+(beta*(reverse-d)-lam*d*(d+1))/SCALE
            best = None
            for (X, Y, Z, P, A, T), table in tables:
                extra = min(m*price+F(Z*D, SCALE) for D, price, _ in cases)
                good = min(v for u, k, v in table if 1 <= u <= n-G+1 and k <= d)
                bad = min((v for u, k, v in table if not u and min_k <= k <= d),
                          default=1000*SCALE*BASE)
                offset = X*n+Y*d+P*gain-A*limit(d, e)+T*count
                amount = extra+(offset+F(G*good+(e-G)*bad, BASE))/SCALE
                if best is None or amount > best:
                    best = amount
            yield cost+best, r, e, G, d

# Other sizes use the ordered-pair comparison for 120. Thousandths.
OUTER = {13: 65, 21: 48, 22: 46, 23: 45, 24: 42, 25: 38, 26: 36,
         27: 33, 28: 32, 29: 30, 30: 28}


def outer(m, r, e):
    theta = F(OUTER.get(m, 0), 1000)
    start = 1+2*m+m*projected(m, r)-theta*(e+1)*(m-1)
    crude = start+m*e*prices(m)[0][r]
    if crude > 123:
        yield crude, r, e, -1, -1
        return
    b = m+1-r
    fees = [[min(position_cost(m, q, s)+theta*rates(m, q, e)[g]
                 for q in range(2, s+1)) for s in range(b, 1, -1)]
            for g in (0, 1)]
    unit = lcm(*(x.denominator for row in fees for x in row))
    low, high = [[integer(x*unit) for x in row] for row in fees]
    for G in range(e if e == r else 0, e+1):
        cases = frontier(122, m, r, e, G)
        if not cases:
            continue
        charges = [0]
        for j in range(e):
            charges = extend(charges, high if j < G else low)
        for D, increment, N in cases:
            bonus = theta*N*(3-F(2, m-2))
            value = start+m*increment+bonus+F(min(charges[D:]), unit)
            yield value, r, e, G, D


def main():
    excess = []
    for m in range(10, 34):
        if m >= 31:
            floor = 1+2*m+m*prices(m)[1]
            print(m, 'raw', floor)
        else:
            calc = central if m in WEIGHTS else outer
            rows = [item for r in range(7, m) for e in range(r, m)
                    for item in calc(m, r, e)]
            floor, r, e, G, last = min(rows)
            if m in WEIGHTS:
                print(m, 'profiles', len(rows), 'floor', floor, 'r e G d', r, e, G, last)
            else:
                print(m, 'weight', OUTER.get(m, 0), 'floor', floor,
                      'r e G deficit', r, e, G, last)
        assert floor > 122
        excess.append(floor-122)
    print('Least excess', min(excess))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    main()
