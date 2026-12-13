"""Direct finite checks for the first query. No external libraries."""
from functools import cache
from itertools import combinations

def subsets(v):
    return [frozenset(a) for n in range(len(v)+1) for a in combinations(v,n)]

def test(m):
    v = frozenset(range(m))
    last = m-1
    def h(s):
        if len(s) <= 2:
            return frozenset()
        if len(s) >= m-1:
            return s
        if s == {0,1,2}:
            return frozenset({0})
        if s == {3,4,last}:
            return frozenset({last})
        return s - ({0} if not {1,2} <= s else set()) - (
            {last} if not {3,4} <= s else set())

    rows = {s:h(s) for s in subsets(v)}
    assert all(x <= s and len(s-x)<=2 for s,x in rows.items())
    assert all(rows[s]<=rows[t] for s in rows for t in rows if s<=t)
    k = m-2
    c = {s:v-rows[v-s] for s in rows if len(s)<k}
    assert all(s<=x<v for s,x in c.items())
    assert all(c[s]<=c[t] for s in c for t in c if s<=t)
    f = frozenset(rows.values())
    assert f == {v-x for x in set(c.values())|{v}}
    assert all(frozenset({i}) in f and v-{i} in f for i in v)

    @cache
    def depth(g):
        if len(g)<=1:
            return 0
        best=0
        for i in v:
            yes = frozenset(x for x in g if i in x)
            if yes and yes!=g:
                best=max(best,1+min(depth(yes),depth(g-yes)))
        return best

    branches=[]
    for i in sorted(v):
        yes=frozenset(x for x in f if i in x)
        branches.append((len(yes),depth(yes),depth(f-yes)))
    print(m,k,len(f),depth(f),branches,flush=True)
    # Count the positive half without the recurrence. Apart from {0}
    # and two exceptional coatoms, every row contains 012. The last
    # label is optional exactly on supersets of 34, plus two coatoms.
    half = 1 + 2**(m-4) + 2**(m-6) + 4
    assert branches[0][0] == half
    if m>=7:
        assert half<2**(k-1)
    if m==7:
        assert branches[0]==(15,3,5)
        assert branches[1]==(33,4,4)
    assert depth(f)>=k

for size in range(6,10):
    test(size)

# Test the rank-four selection on all choices of one extra element
# per pair at m=5, completing triples by their unions if proper.
def selection():
    v = frozenset(range(5))
    pairs = list(combinations(sorted(v),2))
    triples = list(combinations(sorted(v),3))
    options = [[frozenset([a,b])] + [frozenset([a,b,i]) for i in v-{a,b}]
               for a,b in pairs]
    from itertools import product
    total = 0
    for choices in product(*options):
        c = dict(zip(pairs,choices))
        if any(len(c[a,b]|c[a,d]|c[b,d])==5 for a,b,d in triples):
            continue
        total += 1
        def D(a,b):
            return v-c[min(a,b),max(a,b)]
        classes = [(p,{i for i in v-{p} if D(p,i)==w},w)
                   for p in v for w in {D(p,i) for i in v-{p}}]
        p,group,w = max(classes,key=lambda t:len(t[1]))
        for j in w:
            a = next(a for a in group if D(j,p)!=D(j,a))
            for x in [min(D(j,p)&D(j,a)&w)]:
                for side in [[{x},D(j,p),D(j,a),v-{j}],[w,v-{p},v-{a},v]]:
                    assert len({frozenset(r) for r in side})==4
                    assert all(x in r for r in side)
                    assert all((j in r)==(j in side[0]) for r in side)
                    assert any(sum(i in r for r in side)==2 for i in v)
    print('rank-four pair assignments',total)
selection()
