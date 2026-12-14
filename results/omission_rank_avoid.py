"""A040. Arithmetic and two block-order checks for the probabilistic proof."""
from fractions import Fraction as Q


def constants():
    eta = Q(1, 100)
    sigma = eta / 100
    h = eta * sigma / 1000
    t = 1 << 256
    w = 10**13 * t
    assert w > 1000 * t / h
    assert t > 4**20  # 4^W t^(−W/20) < 1
    assert eta - 20 * sigma > eta / 2
    assert 50 + Q(6, 5) * (2 - 50) < 0  # exponent of small dense sets
    assert 4 * 2 * 4 + 8 < 50  # even D <= b^2 gives D^8/N -> 0
    assert 2 * 101 + 100 * 4 <= 602 and 3 * 602 < 8192
    assert 4 / eta * (8 * h) < sigma / 20
    assert sigma / 2 - sigma / 20 - 4 / eta * (8 * h) > sigma / 4
    discarded = (sigma / 20 + 4 * eta + Q(1, 5) + 2 * h
                 + Q(2 * (t + 1), w) + Q(1, 10) + Q(1, 25))
    assert discarded < 1 - sigma / 4
    j = max(4 / eta, 101 * (2 * w + 1))
    c = h / (2 * w)
    eps = c / (24 * j)
    assert 4 * j * eps / c == Q(1, 6) < Q(1, 3)
    print("width bits", w.bit_length(), "fresh exponent", 4 * j * eps / c)


def order_tests():
    cases = distant = 0
    for w in range(2, 9):
        for length in (w, 2*w, 4*w):
            full = list(range(length + 1))
            for x in full:
                new = full[:x] + full[x+1:]
                for v in new:
                    ref = full[1:] if x < v else full[:-1]
                    def block(seq):
                        start = seq.index(v) // w * w
                        return seq[start:start+w]
                    after, view = block(new), block(ref)
                    # Occupancy can be arbitrary. At most one occupied slot
                    # before v in this view can disappear from the new block.
                    before = set(view[:view.index(v)])
                    kept = set(after[:after.index(v)])
                    assert before - kept <= {x}
                    if abs(x - v) > w:
                        assert after == view
                        distant += 1
                    cases += 1
    print("view comparisons", cases, "unchanged at distance above width", distant)


if __name__ == '__main__':
    constants()
    order_tests()
