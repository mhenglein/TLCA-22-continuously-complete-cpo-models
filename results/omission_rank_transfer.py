"""Integer checks of the fractional cover transfer. Units are halves."""
from collections import Counter
from itertools import product


def sub(s):
    return (t for t in range(s+1) if t & ~s == 0)


def verify():
    k, old, new = 7, 15, 48   # masks of core, old labels and new labels
    tested = copies = charges = 0
    for choices in product((1, 2), (1, 4), (2, 4)):
        h = {x: sum({w for edge, w in zip((3, 5, 6), choices)
                     if not edge & ~x}) for x in sub(k)}
        # Average the lower-endpoint and upper-endpoint covers.
        weights = Counter(set(h.values())) + Counter(sub(k))
        for x in sub(k):
            assert sum(c for z, c in weights.items()
                       if not h[x] & ~z and not z & ~x) >= 2
        for y in sub(new):
            for e in sub(old):
                raised = Counter()
                for z, c in weights.items():
                    for part in sub(e):
                        raised[z | y | part] += c
                assert sum(raised.values()) == sum(weights.values()) << e.bit_count()
                copies += len(weights) << e.bit_count()
                for x in sub(old):
                    lower = y | h[x & k] | (x & e)
                    hits = sum(c for z, c in raised.items()
                               if lower & ~z == 0 and z & ~(x | y) == 0)
                    assert hits >= 2
                    capped = sum(min(c, 2) for z, c in raised.items()
                                 if lower & ~z == 0 and z & ~(x | y) == 0)
                    assert capped >= 2
                    tested += 1
                    charges += capped
    print('tournaments 8, lifted intervals', tested,
          'point copies', copies, 'capped half-unit hits', charges)


if __name__ == '__main__':
    verify()
