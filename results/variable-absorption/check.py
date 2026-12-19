from fractions import Fraction as F
from math import comb
def inverse(p,t=F(313,100),m=F(2)):
    a=[[F(i*j,i+j-1)+t/(i+j+1)+m for j in range(1,p+1)]
        +[int(i==j) for j in range(1,p+1)] for i in range(1,p+1)]
    for i in range(p):
        a[i]=[F(x,a[i][i]) for x in a[i]]
        for j in range(p):
            if j!=i:
                a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [r[p:] for r in a]
def half(row):
    l,r=[],[]
    while row:
        l.append(row[0]); r.append(row[-1])
        row=[(x+y)/2 for x,y in zip(row,row[1:])]
    return l,r[::-1]
def subdivide(a):
    return [list(zip(*b)) for b in zip(*(half(row) for row in a))]
def certify(a,d=0):
    if min(map(min,a))>=0: return 1,d
    assert d<16
    results=[certify(c,d+1) for b in subdivide(a) for c in subdivide(b)]
    return sum(x for x,y in results),max(y for x,y in results)
def bern(a):
    p=len(a)
    for _ in range(2):
        a=[[sum(F(comb(k,i),comb(p-1,i))*row[i] for i in range(k+1))
            for k in range(p)] for row in zip(*a)]
    return a
vals=[certify(bern(inverse(p))) for p in range(1,21) if p!=3]
print('squares',sum(n for n,d in vals),max(d for n,d in vals))
def adj(t,m):
    a,b,c,d,e,f=[F(i*j,i+j-1)+t/F(i+j+1)+m for i,j in [(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]]
    return [[d*f-e*e,c*e-b*f,b*e-c*d],[c*e-b*f,a*f-c*c,b*c-a*e],[b*e-c*d,b*c-a*e,a*d-b*b]]

def boxes(t,m):
    a=adj(t,m)
    ll,lh=subdivide(bern(a))
    low,mixed=subdivide(ll)
    _,high=subdivide(lh)
    # First split is in y. Columns in the mixed box start at y=0.
    return [x for mat in [low,high] for row in mat for x in row]+[x for row in mixed for x in row[1:]]

for m in [F(197,100),F(2)]:
    L,M,R=[boxes(t,m) for t in [F(31,10),F(623,200),F(313,100)]]
    assert all(min(l,r,2*w-(l+r)/2)>0 for l,w,r in zip(L,M,R))
    print('cubic signs', 3*len(L))

def poly(a,t):
    return sum(x*t**i for i,x in enumerate(a))
def edge(t):
    d=1+t/3
    m=d-(1-t/6)**2/(2*d)
    c,b,a=[x*12600*24*(3+t) for x in adj(t,m)[0]]
    assert c==poly([196560,196272,34944,1080],t)
    assert b==-poly([408240,443880,86580,3030],t)
    assert a==poly([226800,252000,51492,1974],t)
    disc=poly([-323870400,-382536000,-64115280,32085504,9729436,730876,18145],t)
    assert b*b-4*c*a==36*disc
    return disc
for k in range(7):
    edge(F(k))
assert edge(F(312,100))<0<edge(F(313,100))
x,y=F(1,1000),F(9,10)
g=x*y*((1-x)*(1-y)*(3+5*(1-2*x)*(1-2*y))+F(1,11))
assert g==F(-253431,34375000000)
print('kernel upper bound',g)
# Independent finite-element check with an actual L2 load.
# Eliminate the 200 exterior cells, starting at the grounded end.
h=F(1,100)
diag=1/h+100*h/3
off=-1/h+100*h/6
s=diag
for _ in range(199):
    s=diag-off**2/(diag+s)
assert s>=10
a,b=F(899,1000),F(901,1000)
rhs=[(b**(i+1)-a**(i+1))/(i+1) for i in range(1,4)]
coeff=[sum(z*r for z,r in zip(row,rhs)) for row in inverse(3,F(0),s)]
value=sum(z*x**i for i,z in enumerate(coeff,1))
assert value < -F(1,100000000)
print('indicator response below -1/100000000')
assert poly(inverse(3,F(3),F(5,2))[0],F(7,8))==F(-1645,135536)

# Endpoint and large-degree margins.
from math import factorial
t=F(313,100)
e=2*t**11/factorial(22)
assert sum(t**j/factorial(2*j+1) for j in range(11))+e<F(162,100)
assert sum(t**j/factorial(2*j) for j in range(11))+e<4
assert (11*22+5)*e<F(1,1000)
assert t*(F(1,3)+F(1,164)+F(1,172))<F(112,100)
assert 1+t/4+(F(1,3)+t/30)/4<F(19,10)
assert F(61,100)**2/F(39,10)>F(95,1000)
assert edge(F(312711916,10**8))<0<edge(F(312711918,10**8))
print('threshold between 3.12711916 and 3.12711918')
