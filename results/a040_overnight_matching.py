"""Finite verification of the small induced matching table using support sets."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb

R = {6:(9,10,11), 7:(11,12,12), 8:(14,15,16),
     9:(16,18,18), 10:(17,19,20), 11:(19,21,22)}


def calculation(d):
    vertices = range(d)
    pairs = tuple(combinations(vertices, 2))
    edge = {p: 1 << i for i, p in enumerate(pairs)}

    def matchings(S):
        if not S:
            yield 0
        else:
            for j in S[1:]:
                for rest in matchings(tuple(i for i in S[1:] if i != j)):
                    yield rest | edge[S[0],j]

    choices, inside, match = {}, {}, {}
    for k in range(2, d//2+1):
        candidates = []
        for S in combinations(vertices, 2*k):
            mask = sum(1 << i for i in S)
            inside[mask] = sum(edge[p] for p in combinations(S, 2))
            match[mask] = tuple(matchings(S))
            separate = sum(edge[i,j] for i,j in pairs if (i in S) != (j in S))
            inverted = sum(edge[i,j] for i,j in pairs if i not in S and j in S)
            candidates.append((mask, inside[mask], separate, inverted))
        choices[k] = sorted(candidates)

    @cache
    def feasible(mask, forbidden):
        return any((M & forbidden) == 0 for M in match[mask])

    def solve(profile):
        # Descending matching sizes. The trailing ones need unused pairs.
        def search(rank, taken, apart, need):
            if rank == len(profile) or profile[rank] <= 1:
                return tuple(s for s, _ in taken)
            k = profile[rank]
            after = need-k
            minmask = taken[-1][0] if rank and profile[rank-1] == k else 0
            for s, block, separate, inverted in choices[k]:
                if s <= minmask or inverted & ~apart:
                    continue
                covered = block
                for t, _ in taken:
                    covered |= inside[t]
                if covered.bit_count()+after > len(pairs):
                    continue
                banned = 0
                for t, _ in taken:
                    banned |= block & inside[t]
                if not feasible(s, banned):
                    continue
                updated = [(s, banned)]
                for t, old in reversed(taken):
                    new = old | (inside[t] & block)
                    if not feasible(t, new):
                        break
                    updated.append((t, new))
                else:
                    found = search(rank+1, updated[::-1], apart | separate, after)
                    if found is not None:
                        return found
            return None
        if sum(profile) <= len(pairs):
            return search(0, [], 0, sum(profile))

    def verify(masks, profile):
        # Recover an edge colouring and directly test all induced matchings.
        edges = []
        for s in masks:
            forbidden = 0
            for t in masks:
                if t != s:
                    forbidden |= inside[t]
            edges.append(next(M for M in match[s] if not M & forbidden))
        unused = [bit for bit in edge.values() if all(not bit & inside[t] for t in masks)]
        cols = edges + unused[:profile.count(1)]
        assert [M.bit_count() for M in cols] == list(filter(None,profile))
        assert all(not A & B for A,B in combinations(cols, 2))
        for M in cols:
            ends = [v for p in pairs if M & edge[p] for v in p]
            assert len(set(ends)) == len(ends)
            assert sum(edge[p] for p in combinations(sorted(ends),2)) & sum(cols) == M

    for e, value in enumerate(R[d], 8):
        for m in (value+1, value):
            possible = []
            for row in combinations_with_replacement(range(0, d//2+1), e):
                if sum(row) != m:
                    continue
                profile = row[::-1]
                solution = solve(profile)
                if solution is not None:
                    verify(solution, profile)
                    possible.append(''.join(map(str,profile)))
            assert bool(possible) == (m <= value)
            print(d, e, m, *possible, flush=True)


def limit(d, e):
    """Upper bound by deleting vertices or colours, allowing empty matchings."""
    if d <= 5:
        return comb(d, 2)
    k = min(d, 11)
    j = max(8, min(e, 10))
    return R[k][j-8]*comb(d, 2)*max(e, j)//(comb(k, 2)*j)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    for d in R:
        calculation(d)
