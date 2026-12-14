"""Exact arithmetic for the loss-one mutual-information theorem. Python 3.11+."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

LAMBDA = (F(2), F(9,5), F(38,25), F(59,50))
ROOT = F(283,200)
FAIR = F(29,20)


def tail(h, e, a):
    def low(n):
        return max(a*n, h*n+n*(n-1)//2-e)
    assert low(10) == h*10+45-e and h+10 >= a
    return sum(F(2)**(low(n)-low(n+1)) for n in range(10))+F(2)**(1-h-10)


def analytic():
    assert ROOT**2 > 2
    for a,value in enumerate(LAMBDA):
        t=tail(0,0,a)
        assert (1+ROOT*t)**value.denominator < 2**value.numerator
        print('Fair tail',a,t,value)
    v,t=F(81,101),F(99,101)
    for h in range(8):
        e=h*(7-h)//2
        S=t/8*(h-F(h*(h-1),6)*(1-v**3))
        R=v**h*tail(h,e,4)+(F(e,16*h)*(1-v**h) if h else 0)
        P=F(101,100)**h
        assert P*(1+ROOT*(S+R)) < F(183,100)
    print('Minimum three wins, all eight cases below 1.83')


def tournament(n,code):
    g=[0]*n
    for b,(i,j) in enumerate(combinations(range(n),2)):
        if code>>b&1:
            i,j=j,i
        g[i]|=1<<j
    return g


def orientations(n):
    return (tournament(n,z) for z in range(1<<(n*(n-1)//2)))


def patterns(degrees, a):
    # L vertices are first. Every extra vertex is beaten by a nonempty
    # subset of L. Sort extras by this subset, allowing repetitions.
    h=len(degrees)
    for low in orientations(h):
        missing=[d-g.bit_count() for d,g in zip(degrees,low,strict=True)]
        if min(missing)<0:
            continue
        for size in range(max(missing),sum(missing)+1):
            for masks in combinations_with_replacement(range(1,1<<h),size):
                if [sum((z>>i)&1 for z in masks) for i in range(h)]!=missing:
                    continue
                L=[g|sum(1<<(h+j) for j,z in enumerate(masks) if z>>i&1)
                   for i,g in enumerate(low)]
                if a==3 and degrees==(2,3) and L[1]==(L[0]|1):
                    continue
                for extra in orientations(size):
                    G=L+[((1<<h)-1)^z | (g<<h) for z,g in zip(masks,extra,strict=True)]
                    assert [g.bit_count() for g in G[:h]]==list(degrees)
                    yield G


def families():
    for degrees in [(1,),(2,),(1,1),(1,2),(1,3),(2,3)]:
        yield degrees,4
    for degrees in [(2,2),(2,3),(1,1,3),(1,2,3),(1,3,3)]:
        yield degrees,3
    for h in range(3,6):
        for degrees in combinations_with_replacement([1,2],h):
            if degrees.count(1)<3:
                yield degrees,3


def forest(G):
    # A row can be unchanged or can lose its sole possible loser.
    # Each entry gives (parent, loser) or (-1,-1).
    n=len(G)
    edges=[]
    for x in range(1<<n):
        lost=[i for i,g in enumerate(G) if x>>i&1 and not x&g]
        assert len(lost)<=1
        edges.append((x^(1<<lost[0]),lost[0]) if lost else (-1,-1))
    return edges


def weights(p):
    # probabilities are integer percentages
    W=[1]
    for v in p:
        W=[(100-v)*u for u in W]+[v*u for u in W]
    return W


BITS=18
UNIT=1<<BITS


def log_floor(a,b):
    # Return a lower bound on UNIT*log2(a/b). Repeatedly square a
    # downward-rounded mantissa. The mantissa stays in [1,2).
    assert min(a,b)>0
    k=a.bit_length()-b.bit_length()
    if k<0:
        a<<=-k
    else:
        b<<=k
    if a<b:
        a*=2
        k-=1
    assert b<=a<2*b
    z=(a<<48)//b
    for _ in range(BITS):
        z=(z*z)>>48
        k*=2
        if z>=1<<49:
            z>>=1
            k+=1
    return k


def lower(edges, e, p, steps):
    # Integer iteration finds positive row probabilities w/B.
    # Only the final column sums, not convergence, enter the proof.
    B=1<<48
    W=weights(p)
    D=100**len(p)
    assert sum(W)==D
    q=W[:]
    for _ in range(steps):
        z=[0 if t<0 else min(B-1, B>>e[i], max(1,B*q[t]//(q[t]+q[x])))
           for x,(t,i) in enumerate(edges)]
        q=[u*(B-b) for u,b in zip(W,z,strict=True)]
        for x,(t,i) in enumerate(edges):
            if t>=0:
                q[t]+=W[x]*z[x]
    # For y=x the factor is (B-z[x])*D/q[y], and for y=parent[x]
    # it is z[x]*D/q[y]. Verify every column and average the least
    # possible log factor over the allowed range of the loss probability.
    sums=[0]*len(q)
    info=0
    for x,(t,i) in enumerate(edges):
        sums[x]+=W[x]*(B-z[x])
        stay=log_floor((B-z[x])*D,q[x])
        amount=16*stay
        if t>=0:
            assert 0<=e[i]<=4
            sums[t]+=W[x]*z[x]
            drop=log_floor(z[x]*D,q[t])
            amount+=min(0,drop-stay)*(16>>e[i])
        info+=W[x]*amount
    assert sums==q
    return F(info,16*UNIT*D)


def outside(p,h,a):
    q=F(prod(100-u for u in p[:h]),100**h)
    if a==3:
        return 2*q
    assert a==4
    n=len(p)
    return q*sum(w*LAMBDA[max(0,4-n+x.bit_count())]
                 for x,w in enumerate(weights(p[h:])))/100**(n-h)


def biases(degrees,n):
    h=len(degrees)
    for low,high in [(65,55),(65,60),(70,60),(75,60),(75,50)]:
        yield [low]*h+[high]*(n-h)
    yield [{1:75,2:65,3:60}[d] for d in degrees]+[55]*(n-h)
    for short in [(80,60,60),(70,65,55,50,60),(70,65,55,55,60),
                  (80,60,55,60,50),(80,60,55,60,55),(75,65,55,60),
                  (80,60,65,55,50),(80,60,55,60),(75,65,65,55)]:
        if len(short)==n:
            for x,y in product(sorted(set(permutations(short[:h]))),
                               sorted(set(permutations(short[h:])))):
                yield list(x+y)


def check_patterns():
    total=0
    bottom=F(2)
    fair=F(2)
    for degrees,a in families():
        h=len(degrees)
        count=0
        for G in patterns(degrees,a):
            n=len(G)
            assert n<=7
            e=[0]*h+[max(0,a-g.bit_count()) for g in G[h:]]
            edges=forest(G)
            p=[50]*n
            diff=lower(edges,e,p,40)-outside(p,h,a)-n+FAIR
            assert diff>0,(degrees,a,G,diff)
            fair=min(fair,diff)
            for p in biases(degrees,n):
                diff=lower(edges,e,p,40)-outside(p,h,a)-n+1
                if diff>F(1,4096):
                    break
            assert diff>F(1,4096),(degrees,a,G,diff)
            bottom=min(bottom,diff)
            count+=1
        if count:
            print('Profile',degrees,'remaining minimum',a,'cases',count,flush=True)
        total+=count
    assert total==1127
    print('All patterns',total,'fair slack',fair,'biased slack',bottom)


def triangles():
    core=[2,4,1]
    # T, T with one outside sink, T with two successive outside sinks.
    for n,p,lam,goal in [(3,[50]*3,F(2),FAIR),(3,[67]*3,FAIR,1),
                         (4,[67]*3+[51],FAIR,1),(5,[67]*3+[51,51],F(2),1)]:
        G=core+[(1<<j)-1 for j in range(3,n)]
        diff=lower(forest(G),[0]*n,p,128)-lam*F(prod(100-v for v in p),100**n)-n+goal
        assert diff>F(1,4096),(p,diff)
        print('Triangle',p,'slack',diff)


if __name__=='__main__':
    analytic()
    triangles()
    check_patterns()
