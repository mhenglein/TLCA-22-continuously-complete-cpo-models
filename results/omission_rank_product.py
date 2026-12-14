"""Exact constants and independent finite controls for product inputs at loss one."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def tail(h, e, a):
    def low(n):
        return max(a*n, h*n+n*(n-1)//2-e)
    assert low(8) == h*8+28-e and h+8 >= a
    return sum(F(2)**(low(n)-low(n+1)) for n in range(8))+F(2)**(1-h-8)


def constants():
    v,t,w,u=F(8,13),F(12,13),F(9,29),F(21,29)
    for p,x,y in [(F(3,5),v,t),(F(7,10),w,u)]:
        s=2*p-1
        assert (1-s)**2/(1+s*s)==x and (1-s*s)/(1+s*s)==y
    bound=F(248,125)
    assert tail(0,0,0)==2
    for h in range(6):
        e=h*(5-h)//2
        T=tail(h,e,3)
        S=t/4*(h-F(h*(h-1),4)*(1-v*v))
        R=v**h*T+(e*(1-v**h)/(8*h) if h else 0)
        z=F(26,25)**h*(1+S+R)
        assert z<bound
        print("No one-win label, two-win count",h,"tail",T,"bound",z)
    T=tail(1,1,2)
    assert T==F(15,16) and t>w and 1>v
    P=F(29*26,25**2)
    assert P*(1+u*v/2+w*T+(t-w)/8)==F(9593,5000)<bound
    assert P*(1+u*v/2+w*v*T+(t-w*v)/4+2*w*(1-v)/4)==bound
    T=tail(2,1,2)
    assert T==F(5,8)
    P=F(26**2*29,25**3)
    assert P*(1+t*w/2+u*v/2+v*w*T+v*(t-w)/4)==F(30968,15625)<bound
    assert F(8,729)*(172+F(15,2))==F(1436,729)<bound
    print("All bounds pass.")


def choose_bias(out):
    m=len(out)
    biases=[F(1,2)]*m
    deg=list(map(len,out))
    if 0 in deg:
        biases[deg.index(0)]=F(1)
        return biases
    low=[i for i,d in enumerate(deg) if d==1]
    if len(low)==0:
        for i,d in enumerate(deg):
            if d==2:
                biases[i]=F(3,5)
    elif len(low)==1:
        x,=low
        y,=out[x]
        biases[x]=F(7,10)
        biases[y]=F(3,5)
    elif len(low)==2:
        x,y=low
        if x in out[y]:
            x,y=y,x
        z,=out[y]
        biases[x]=biases[z]=F(3,5)
        biases[y]=F(7,10)
    else:
        assert len(low)==3
        for i in low:
            biases[i]=F(2,3)
    return biases


def weights(out,p):
    return [prod(v.numerator if x>>i&1 else v.denominator-v.numerator
                 for i,v in enumerate(p)) for x in range(1<<len(out))]


def forest(out):
    # Every input can map to itself or to the subset obtained by deleting
    # its sole possible loser. The latter edges form a rooted forest.
    child=[[] for _ in range(1<<len(out))]
    roots=[]
    for x in range(len(child)):
        lose=[i for i,g in enumerate(out) if x>>i&1 and all(not x>>j&1 for j in g)]
        assert len(lose)<=1
        if lose:
            child[x^(1<<lose[0])].append(x)
        else:
            roots.append(x)
    return child,roots


def max_collision(out,p):
    a=weights(out,p)
    child,roots=forest(out)
    score=[None]*len(a)
    for x in reversed(range(len(a))):
        # State 0 offers this mass to x's parent. State 1 keeps it at x.
        best=[0,0]
        for send in range(1<<len(child[x])):
            mass=extra=0
            for i,y in enumerate(child[x]):
                if send>>i&1:
                    mass+=a[y]
                    extra+=score[y][0]
                else:
                    extra+=score[y][1]
            for j in range(2):
                best[j]=max(best[j],extra+(mass+j*a[x])**2)
        score[x]=best
    return F(len(a)*sum(score[x][1] for x in roots),sum(a)**2)


def finite(n):
    pairs=list(combinations(range(n),2))
    top=F(0)
    for w in range(1<<len(pairs)):
        out=[set() for _ in range(n)]
        for b,(i,j) in enumerate(pairs):
            if w>>b&1:
                i,j=j,i
            out[i].add(j)
        p=choose_bias(out)
        best=max_collision(out,p)
        assert sum(v!=F(1,2) for v in p)<=5
        if all(out):
            assert best<=F(248,125)
            top=max(top,best)
        else:
            assert best==2
    print(n, 1 << len(pairs), "tournaments, maximum without sink", top if n >= 3 else "n/a")


if __name__ == "__main__":
    constants()
    for n in range(1, 6):
        finite(n)
