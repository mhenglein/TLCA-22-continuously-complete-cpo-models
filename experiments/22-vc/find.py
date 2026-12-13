"""Look for failure of shattering. Restrict to witnesses with all coatoms."""
from itertools import combinations
import z3 as z

def search(n,k,mode):
    v = range(n)
    s = z.SolverFor("QF_FD")
    s.set(timeout=15000)
    rows = {u:[z.Bool(f"x{u}_{i}") for i in v]
            for a in range(k) for u in combinations(v,a)}
    for u,r in rows.items():
        s.add(z.Or([z.Not(x) for x in r]))
        for i in u:
            s.add(r[i])
            p = rows[tuple(j for j in u if j!=i)]
            for x,y in zip(p,r):
                s.add(z.Implies(x,y))
    for i in v:
        s.add(z.Or([z.And([r[j] for j in v if i!=j]) for r in rows.values()]))
    for a in combinations(v,k):
        # The empty trace follows from all coatoms. Top supplies full.
        b = [z.Bool(f"b{a}_{i}") for i in a]
        s.add(z.Or(b),z.Not(z.And(b)))
        for r in rows.values():
            s.add(z.Or([r[i]!=x for i,x in zip(a,b)]))
    if mode=="sharp":
        flags=[]
        for m in range(2**n):
            flag=z.Bool(f"used{m}")
            flags.append(flag)
            for r in rows.values():
                s.add(z.Or([flag]+[r[i] != bool(m>>i&1) for i in v]))
        s.add(z.AtMost(*flags,2**k-1))
    if mode=="split":
        for a in combinations(v,k-1):
            b = [z.Bool(f"t{a}_{i}") for i in v]
            for r in list(rows.values())+[[z.BoolVal(True)]*n]:
                s.add(z.Implies(z.And([r[i]==b[i] for i in a]),
                                z.And([r[i]==b[i] for i in v])))
    ans = s.check()
    print(n,k,ans,flush=True)
    if ans == z.sat:
        m=s.model()
        print({u:tuple(i for i in v if z.is_true(m[r[i]])) for u,r in rows.items()},flush=True)
        return True

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    parser.add_argument("size", type=int)
    parser.add_argument("mode", choices=["plain", "sharp", "split"])
    args = parser.parse_args()
    search(args.size, args.rank, args.mode)
