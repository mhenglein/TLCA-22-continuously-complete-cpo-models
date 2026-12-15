"""Finite controls for the omission graph at an eight-cover. Python 3.12.4."""
from itertools import combinations, combinations_with_replacement, product
from math import comb


def clique_caps(r):
    """Delete a nonisolated vertex of smallest positive degree."""
    caps = [0]
    for e in range(1, 29):
        caps.append(max(caps[e - d] + sum(comb(d, j - 1) for j in r)
                        for d in range(1, 8) if d * (d + 1) <= 2 * e))
    return caps


def graphs(rem, masks=()):
    """Generate graphs with prescribed degrees by revealing each edge once."""
    if not rem:
        yield masks
        return
    i = len(masks)
    if max(rem) >= len(rem):
        return
    for neighbors in combinations([j for j in range(1, len(rem)) if rem[j]], rem[0]):
        rest = list(rem[1:])
        mask = 0
        for j in neighbors:
            rest[j - 1] -= 1
            mask |= 1 << (i + j)
        yield from graphs(rest, masks + (mask,))


def cliques(masks):
    """Triangles and 4-cliques, using only edges to higher-numbered vertices."""
    total = 0
    for mask in masks:
        while mask:
            bit = mask & -mask
            mask ^= bit
            common = mask & masks[bit.bit_length() - 1]
            total += common.bit_count()
            while common:
                x = common & -common
                common ^= x
                total += (common & masks[x.bit_length() - 1]).bit_count()
    return total


def graph_check():
    # First seven vertices are viable, ordered by degree. Ties can repeat cases.
    for e in (13, 14, 15):
        count = best = 0
        for degrees in combinations_with_replacement(range(max(3, e - 11), 8), 7):
            last = 2 * e - sum(degrees)
            if 0 <= last <= 7:
                for masks in graphs(degrees + (last,)):
                    best = max(best, cliques(masks))
                    count += 1
        assert count and best <= 15
        print(f"edges={e} ordered_degree_graphs={count} max_triangles_plus_four_cliques={best}")


def price_check():
    assert (comb(6, 2), comb(6, 3), comb(5, 4)) == (15, 20, 5)
    for b, q, absent in product((3, 4), range(2, 7), (0, 1)):
        v = q - absent
        u = max(0, min(5, q) - b)
        assert v <= b + u + (v == 6) - (q == 2)

    caps = clique_caps((3, 4))
    four = clique_caps((4,))
    print("clique caps for 0..13 edges", caps[:14])
    assert max(four[:14]) == 6

    # With L >= 5 the extra lifts alone give at least p + 24g at m >= 10.
    for extra in range(1, 5):
        candidates = []
        for physical in range(16 + extra):
            for e in range(physical + 1):
                for d in range(max(0, physical - 10 - extra), min(7, 2 * e // 7) + 1):
                    cap = caps[e]
                    if 13 <= e <= 15 and d >= max(3, e - 11):
                        cap = min(cap, 15)
                    u = max(0, 35 - cap, physical + 3 - 3 * extra,
                            10 + physical - extra - d - comb(d, 2) - comb(d, 3))
                    assert 6 * (extra - 1) + u >= 19           # m >= 10
                    if 7 * (extra - 1) + u < 20:               # m >= 11
                        assert extra == 1 and e <= 13 and u == 19
                        assert 15 - four[e] >= 9
                    if extra == 2 and u == 13:
                        assert u == physical + 3 - 3 * extra
                    candidates.append(u)
        print(f"extra={extra} lower_bound_U={min(candidates)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    graph_check()
    price_check()
