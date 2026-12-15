"""Certificate for notes/2026-12-15-a040-entropy.md. All endpoints round outwards.

Run python3 -B results/a040_overnight_entropy.py with assertions enabled.
"""
S = 1 << 54
N = 64


def ceil(n, d):
    assert d > 0
    return -(-n // d)


def frac(a, b=1):
    return (a*S // b, ceil(a*S, b))


zero = frac(0)
one = frac(1)
half = frac(1, 2)


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def sub(x, y):
    return (x[0]-y[1], x[1]-y[0])


def mul(x, y):
    a, b = x
    c, d = y
    z = (a*c, a*d, b*c, b*d)
    return (min(z)//S, ceil(max(z), S))


def inv(x):
    assert x[0] > 0
    return (S*S//x[1], ceil(S*S, x[0]))


def div(x, y):
    return mul(x, inv(y))


def ln_small(a,b):
    # 1 <= a/b <= 2.  0 <= (a-b)/(a+b) <= 1/3.
    assert b <= a <= 2*b
    x = (a-b)*S // (a+b)
    y = ceil((a-b)*S, a+b)
    x2 = x*x//S
    y2 = ceil(y*y,S)
    l = h = 0
    for k in range(31,0,-2):
        l = 2*S//k + l*x2//S
        h = ceil(2*S,k) + ceil(h*y2,S)
    # 2*(1/3)^33 / (33*(1-1/9)) < 1/S
    assert 18*S < 33*8*3**33
    return (l*x//S, ceil(h*y,S)+1)


ln2 = ln_small(2,1)


def ln_point(a):
    assert a > 0
    n = a.bit_length()-S.bit_length()
    return add(ln_small(a,1<<(a.bit_length()-1)),mul(frac(n),ln2))


def ln(x):
    return (ln_point(x[0])[0],ln_point(x[1])[1])


def exp_neg_point(a):
    # e^(a/S) by exponentiating -a/(32S), then powering and inverting.
    assert -16*S <= a <= 0
    x = (-a)//32
    y = ceil(-a, 32)
    l = h = S
    for j in range(18,0,-1):
        l = S + l*x//(S*j)
        h = S + ceil(h*y,S*j)
    # R <= 2^(-19)/(19! * (1-1/40)) < 1/S
    assert S*40 < (1<<19)*121645100408832000*39
    h += 1
    for _ in range(5):
        l = l*l//S
        h = ceil(h*h,S)
    return inv((l,h))


def exp_neg(x):
    return (exp_neg_point(x[0])[0],exp_neg_point(x[1])[1])


from math import log2
A = frac(27,50)
C = frac(51,25)
cap = frac(18,25)
base = sub(one,cap)
tiny = S >> 20
Lbase = ln(base)
assert mul(A, sub(zero,Lbase))[1] < cap[0]
assert 2**50 * 7**27 > 25**27


def row_params():
    rows = []
    for j in range(N):
        t = frac(j,N)
        mid = add(mul(sub(one,t),exp_neg(mul(A,Lbase))),mul(t,base))
        rho = div(sub(zero,ln(mid)),sub(zero,Lbase))
        assert rho[0] > 0 and rho[1] < S
        rows.append(rho)
    return rows


rows = row_params()


def guesses(x):
    # Floating point only chooses rational tangents. check() validates them.
    v = min(.72, .5+.8*x)
    p = 1-v
    a = .54
    radii = [x**(rho[0]/S) for rho in rows]
    lo = .5*x
    hi = x
    for it in range(20):
        mid = (lo+hi)/2
        deriv = 0
        for r in radii:
            u = (mid/r)**(1/(1-a))
            if u > mid:
                deriv -= a*p*log2(1+v*u/p)/((1-a)*u)
            deriv += v*log2(1+p/(v*max(mid,u)))
        if deriv > 0:
            lo = mid
        else:
            hi = mid
    for r in radii:
        u = (lo/r)**(1/(1-a))
        k = min(S,max(1,round(S*max(lo,u))))
        yield (k,k), u>lo


def check(lo,hi):
    x = (lo,hi)
    v = tuple(min(cap[j],r) for j,r in enumerate(add(half,mul(frac(4,5),x))))
    p = sub(one,v)
    Lp = ln(p)
    Lx = ln(x)
    Lx = Lx[0], min(0,Lx[1])
    q = sub(one,exp_neg(mul(A,Lp)))
    penalty = add(one,div(add(mul(v,ln(v)),mul(p,Lp)),ln2))
    target = mul(mul(C,q),exp_neg(mul(A,Lx)))
    const = zero
    linear = zero
    for rho,(u,power) in zip(rows,guesses((lo+hi)/(2*S)),strict=True):
        assert 0 < u[0] == u[1] <= S
        vu = mul(v,u)
        P = div(mul(p,ln(add(one,div(vu,p)))),ln2)
        R = div(mul(v,ln(add(one,div(p,vu)))),ln2)
        if power:
            Lu = ln(u)
            Lu = Lu[0], min(0,Lu[1])
            R = sub(R,div(mul(A,P),mul(sub(one,A),u)))
            P = div(mul(P,exp_neg(mul(rho,Lx))),mul(sub(one,A),exp_neg(mul(A,Lu))))
        const = add(const,P)
        linear = add(linear,R)
    left = add(const,mul(x,(0,max(0,linear[1]))))
    return left[1] < mul(frac(N),sub(target,penalty))[0]


def main():
    todo = [(tiny, S)]
    done = 0
    shortest = S
    while todo:
        lo,hi = todo.pop()
        if check(lo,hi):
            done += 1
            shortest = min(shortest,hi-lo)
            continue
        mid = (lo+hi)//2
        assert lo < mid < hi, (lo,hi)
        todo.extend(((lo,mid),(mid,hi)))
    print(N, done, shortest, S)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()
