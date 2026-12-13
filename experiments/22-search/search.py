"""Exact SAT with explicit output masks. No model assumptions."""
from itertools import combinations
import json
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def masks(bits, size):
    for t in combinations(bits, size):
        yield sum(t)


def encode(m, k, budget, reduced=False, peak=None):
    assert 2 <= k <= m and 0 <= budget
    bits = [1 << i for i in range(m)]
    pool = IDPool()
    used = {}
    rows = {}
    clauses = []
    for r in range(k):
        for s in masks(bits, r):
            free = [b for b in bits if not b & s]
            cap = 0 if reduced and r < 2 else m-k
            if peak is not None and r == 2:
                cap = peak-2
            row = {}
            rows[s] = row
            for d in range(cap+1):
                for extra in masks(free, d):
                    out = s | extra
                    var = pool.id(('row', s, out))
                    row[out] = var
                    used[out] = pool.id(('used', out))
                    clauses.append([-var, used[out]])
                    for b in free:
                        lit = pool.id(('bit', s, b))
                        clauses.append([-var, lit if extra & b else -lit])
            clauses.append(list(row.values()))
            for b in bits:
                if s & b:
                    for x in free:
                        clauses.append([-pool.id(('bit', s ^ b, x)), pool.id(('bit', s, x))])
    if reduced:
        for b in bits:
            # A budget flag can be true even when nobody chose the output.
            # Require an actual occurrence, not just a reserved slot.
            coatom = sum(bits) - b
            clauses.append([row[coatom] for row in rows.values() if coatom in row])
    if peak is not None:
        clauses.append([rows[3][(1 << peak)-1]])
    clauses.extend(CardEnc.atmost(list(used.values()), budget, vpool=pool,
                                 encoding=EncType.cardnetwrk).clauses)
    return clauses, rows


def solve(m, k, budget, reduced=False, peak=None, limit=10000):
    formula, rows = encode(m, k, budget, reduced, peak)
    with Solver(name='g4', bootstrap_with=formula) as sat:
        sat.conf_budget(limit)
        status = sat.solve_limited()
        result = dict(m=m, k=k, budget=budget, reduced=reduced, peak=peak,
                      limit=limit, status={True:'SAT', False:'UNSAT', None:'UNKNOWN'}[status])
        if status:
            yes = set(sat.get_model())
            result['table'] = {str(s): next(o for o,v in row.items() if v in yes)
                               for s,row in rows.items()}
        return result


if __name__ == '__main__':
    for m,k in [(2,2),(3,2),(4,3),(5,4),(6,5),(6,6)]:
        for n in [2**k-2,2**k-1]:
            print(json.dumps(solve(m,k,n)), flush=True)
    for p in range(2,5):
        print(json.dumps(solve(8,6,62,True,p)), flush=True)
