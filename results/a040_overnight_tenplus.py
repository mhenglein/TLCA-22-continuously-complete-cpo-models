"""Integer and rational checks for notes/2026-12-15-a040-tenplus.md."""

from fractions import Fraction as F
from functools import cache

from a040_overnight_inner import inner, free
from a040_overnight_124 import projected


TARGET = F(155, 2)
B = F(5, 13)
FIVE, FOUR, THREE = 1, F(5, 4), F(5, 3)


def adjust(value, unit):
    return value+F(unit-3948, 600)


def prices():
    assert 10*3948 == 47*840
    six = min(6+F(3, 4), 7)+3*B
    seven = 7*FOUR
    eight = 8*THREE
    high = min(F(25, 4)+9*B, 6+10*B, eight)
    assert min(six, seven, eight) >= F(79, 10)
    assert high >= F(97, 10)
    assert min(3+6*B+F(3, 4), F(25, 4)) >= 6
    assert 5*high+5*6 >= TARGET
    assert eight+3*high+6*6 >= TARGET
    assert 2*eight+high+7*6 >= TARGET

    # With at most three short lists and at most one unlisted short index.
    mixed = {
        'maximum': adjust(4*FOUR+1+4*B, 3740),
        'five': min(adjust(F(25, 4)+(10-e)*B, 3650+100*e)
                    for e in range(11)),
        'six nonsink': adjust(6+3*B, 6*150+25*120+3*20),
        'six sink at least three': adjust(1+5*FOUR, 150+5*210+23*120),
        'six sink at most two': adjust(1+5*FOUR+4*B, 3650),
        'seven': adjust(7+F(3, 4), 3726),
        'three marks': adjust(7+F(1, 2), 4010),
    }
    unlisted = adjust(min(six, seven), 4010)
    low = adjust(high, 3650)
    cheap = min(mixed.values())
    assert cheap >= F(717, 100)
    assert unlisted >= 8 and low >= 9
    assert 9*cheap + adjust(eight, 4010) >= TARGET
    assert 6*unlisted + low + 3*cheap >= TARGET
    print("Adjusted floor by listed case")
    for label, value in mixed.items():
        print(label, value)

    # Without short indices and at most three indices with cover size 7 or more,
    # at least one outside mark at a maximum forces a tiny incident.
    top = 1+3*FOUR+THREE+4*B
    assert top >= F(79, 10)
    # At most two indices with minimum cover at least seven.
    for g in range(3):
        selected = (5-g)*THREE+g*FOUR
        other = min(top, selected, 6+3*B+F(3, 4), 7+F(3, 4), six)
        assert (10-g)*other+g*seven >= TARGET
    # With exactly three such indices, improve three entries of the general table.
    mixed['maximum'] = adjust(top, 3740)
    mixed['six nonsink'] += F(3, 4)
    mixed['six sink at least three'] += 2*(THREE-FOUR)
    mixed['three marks'] = mixed['seven']
    assert 7*min(mixed.values())+3*adjust(seven, 4010) >= TARGET
    assert 6*cheap+4*adjust(seven, 4010) >= TARGET
    print("No short index, maximum at g<=3", top)


@cache
def tenplus(m):
    assert 17 <= m <= 20
    p, c, d = (F(1, m-i) for i in (3, 4, 5))
    A = (d-p)/5
    assert (c-p)/6 >= B*A
    val = 47*p+TARGET*A
    assert min(inner(m, 9), free(p, c, d), 48*p+60*A) >= val
    assert val == (47+F(31, m-5))*p
    return val


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    prices()
    print('m, price, ratio to p, gain over 124 in units of p')
    for m in range(17, 21):
        val = tenplus(m)
        print(m, val, val*(m-3), (val-projected(m, 10))*(m-3))
