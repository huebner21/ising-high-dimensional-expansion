"""Independent check from the typeset Table I and (12) of arXiv:1209.3592.
Keep only [v^m q^(m-j)] with j<=11. No finite-dimensional data or fitted values.
"""
from fractions import Fraction as Q
assert __debug__
top = """1
1
1 -1
1 -2 1
1 -3 2 1
1 -4 4 2 -3
1 -5 7 -2 12 -23
1 -6 11 -8 33 -88 61
1 -7 16 -17 33 77 -652 813
1 -8 22 -30 41 782/3 -5576/3 10594/3 -6145/3
1 -9 29 -48 60 595/3 1132/3 -41404/3 141125/3 -45837
1 -10 37 -72 94 128 2791 -112408/3 140651 -628610/3 105297
1 -11 46 -103 148 110/3 7411/3 -4413 -788360/3 5431963/3 -13319981/3 3721963
1 -12 56 -142 228 -278/3 6760/3 90088/3 -2268283/3 4828108 -13659106 52372552/3
1 -13 67 -190 341 -282 2163 80084/3 -633892/3 -14257841/3 179124608/3 -269431329
1 -14 79 -248 495 -1678/3 6724/3 23674 347769 -78796706/5 468273229/3 -2167816142/3
1 -15 92 -317 699 -2879/3 7663/3 62404/3 951902/3 -29340047/5 -1222190629/15 1842802906
1 -16 106 -398 963 -1526 3198 53594/3 872213/3 62822606/15 -1721035544/5 24837980998/5
1 -17 121 -492 1298 -6931/3 12916/3 14580 803611/3 58164043/15 -6630346477/45 -18614162023/15
1 -18 137 -600 1716 -10124/3 18163/3 31678/3 746245/3 10791224/3 155233339/3 -119093401726/15
1 -19 154 -723 2230 -4792 8677 15815/3 701276/3 50129237/15 48537033 -18335572678/5"""
N=11
c=[[Q(v) for v in row.split()] for row in top.splitlines()]
assert len(c)==21 and all(len(a)==min(12,max(1,i)) for i,a in enumerate(c))
published=list(map(Q,'1 -1 -4/3 -13/3 -979/45 -2009/15 -176749/189 -6648736/945 -765907148/14175 -5446232381/14175 -829271458256/467775 164976684314/22275'.split()))
def mul(x,y):
    return [sum(x[k]*y[i-k] for k in range(i+1)) for i in range(N+1)]
def inv(x):
    assert x[0]==1
    r=[Q(1)]
    for i in range(1,N+1): r.append(-sum(x[j]*r[-j] for j in range(1,i+1)))
    return r
# Substitute the published reciprocal first. Obtain y=q*tanh(t/R), t=1/q,
# from the differential equation d tanh(z)/dz = 1-tanh(z)^2.
def y_from(R):
    X=inv(R)
    b=[Q(0),Q(1)]
    b.append(Q(0))
    for j in range(3,N+2):
        b.append(-sum(b[k]*b[j-1-k] for k in range(1,j-1))/j)
    s=[Q(0)]*(N+1)
    for k in range(N+1,0,-1):
        s=mul(s,X)
        s[k-1]+=b[k]
    return mul(s,X)
def residual(R):
    # Compute [y^m] chi^-1 in truncated t-arithmetic before substituting y.
    a=[[Q(1)]+[Q(0)]*N]
    for m in range(1,21):
        row=[Q(0)]*(N+1)
        for k in range(1,m+1):
            for i,v in enumerate(c[k]):
                for j in range(N+1-i):
                    row[i+j]-=v*a[m-k][j]
        assert m==1 or all(v==0 for v in row[:(m+1)//2]),(m,row)
        a.append(row)
    y=y_from(R)
    total=[Q(0)]*(N+1)
    for p in reversed(a):
        total=[x+v for x,v in zip(mul(total,y),p)]
    return total
z=residual(published)
print('Known part of equation residual through order 11:',*[str(v) for v in z])
assert all(v==0 for v in z[:-1])
print('Necessary sum of the two missing entries:',-z[-1])
print('Reduced denominator:',z[-1].denominator)
assert z[-1].denominator%5==0
# Solve for the missing shift, and convert the printed series to q*tanh K.
from top_coefficients import diagonals,pairings
delta=sum(diagonals(11,pairings()))
corrected=published.copy()
corrected[-1]-=z[-1]+delta
assert residual(corrected)==[Q(0)]*N+[-delta]
print('Corrected reciprocal and direct coefficients',corrected[-1],inv(corrected)[-1])
print('Corrected q*tanh K, order 11:',y_from(corrected)[-1])
N=12
Y=y_from(published+[Q(6495334834824112,638512875)])
print('q*tanh K implied by the printed (12):',*Y)
assert Y[-2:]==[0,0]
