"""Rank seven budgets 125 and 126, 28 through 33 labels."""
from fractions import Fraction as F

from a040_overnight_119 import rates
from a040_overnight_123 import position_cost


LIFTS = dict(enumerate((60, 52, 49, 47, 45, 41, 38, 37, 35, 34, 34, 33, 32,
                         32, 31, 31, 30), 7))


def rows(m):
    theta = F(33, 1000)
    for r in range(7, m):
        t = m-1-r
        lifts = LIFTS.get(r, max(0, 62-2*r))
        for e in range(r, m):
            fees = [[min(position_cost(m, q, s)+theta*rates(m, q, e)[g]
                         for q in range(2, s+1)) for s in range(t+2, 1, -1)]
                    for g in (0, 1)]
            start = 1+2*m+m*F(lifts, m-3)-theta*(e+1)*(m-1)
            slope = min(((v-row[0])/j for row in fees
                         for j, v in enumerate(row) if j), default=0)
            assert slope >= 0
            for G in range(e if e == r else 0, e+1):
                D = t+max(0, 2*r-e-G)*(r-3)
                value = start+G*fees[1][0]+(e-G)*fees[0][0]+D*slope
                yield value, r, e, G


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print('m profiles floor r e G')
    for m in range(28, 34):
        results = list(rows(m))
        print(m, len(results), *min(results))
        assert min(results)[0] > 126
