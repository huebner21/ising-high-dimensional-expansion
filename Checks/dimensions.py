"""Elementary safe bounds for the hypercubic ferromagnet, all comparisons rational."""
from fractions import Fraction as F
from math import comb, ceil

if not __debug__:
    raise RuntimeError("Enable assertions for the verification")

def canon(a):
    t={}
    for i in a:
        if abs(i) not in t:t[abs(i)]=(1 if i>0 else -1)*(len(t)+1)
    return tuple((1 if i>0 else -1)*t[abs(i)] for i in a)

def next_steps(a,d):
    k=max(map(abs,a),default=0)
    for h in range(1,min(k+1,d)+1):
        for i in ((h,-h) if h<=k else (h,)):
            pos=[0]*d
            for j in (i,)+a[::-1]:
                pos[abs(j)-1]+=1 if j>0 else -1
                if not any(pos):break
            else:
                yield canon((a+(i,))[-7:]),1 if h<=k else 2*(d-k)

def walk(d,cap):
    states={()}
    for _ in range(7):
        states={b for a in states for b,w in next_steps(a,d)}
    ix={a:i for i,a in enumerate(sorted(states))}
    T=[[(ix[b],w) for b,w in next_steps(a,d)] for a in ix]
    v=[1]*len(T)
    def apply(u):
        return [sum(m*u[b] for b,m in row) for row in T]
    for _ in range(12):
        v=apply(v)
    assert min(v)>0
    assert all(10000*b<=cap*a for a,b in zip(v,apply(v)))
    t=F(10000,cap)
    print("dimension",d,"states",len(states),"verified growth cap",cap,"/ 10000")
    return t+t**3/3


def three_terms(d):
    t = F(1,2*d)
    return t + t*t + F(7,3)*t**3


def upper_bounds(last, m=16):
    # a[n] is the sum of squares of the multinomial coefficients in d letters.
    a = [1]*m
    out = {}
    for d in range(2,last+1):
        a = [sum(comb(n,k)**2*a[k] for k in range(n+1)) for n in range(m)]
        if d < 3:
            continue
        q = 2*d
        moments = [F(comb(2*n,n)*a[n], q**(2*n)) for n in range(m)]
        assert moments[2] == F(3,q*q) - F(3,q**3)
        out[d] = (sum(moments) + F(2*m-1,d-2)*moments[-1])/q
    return out


if __name__ == "__main__":
    caps = {3:47780,4:68303,5:88679}  # Table 2, Pönitz and Tittmann
    scale = 10**6
    L = {2:440000}
    H = {d:ceil(scale*y) for d,y in upper_bounds(20).items()}
    for d in range(3,21):
        a = walk(d,caps[d]) if d in caps else three_terms(d)
        L[d] = int(scale*a)
    print("d    L*10^6   H*10^6   max relative errors (basis points) for one and three terms")
    for d in range(3,21):
        assert L[d] < H[d]
        if d <= 9:
            assert d*H[d] < (d-1)*L[d-1]
            assert H[d]**2 < L[d-1]*L[d+1]
        errors = [ceil(10000*(1-x*scale/H[d])) for x in (F(1,2*d), three_terms(d))]
        if d >= 7:
            assert errors[1] < 100
        print(d,L[d],H[d],*errors)
    print("Strict comparisons with outward-rounded endpoints passed for d = 3,...,9.")

