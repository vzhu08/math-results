from fractions import Fraction as F
from math import comb
def inverse(p,t=F(31,10),m=F(61,30)):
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
def split(c,d=0):
    if min(c)>=0:return 1,d
    assert d<16
    a=[];b=[]
    while c:
        a.append(c[0]<<(len(c)-1)); b.append(c[-1]<<(len(c)-1))
        c=[x+y for x,y in zip(c,c[1:])]
    n,h=split(a,d+1); m,k=split(b[::-1],d+1)
    return n+m,max(h,k)
def P(n,k):
    return (-1)**(n-k)*comb(n,k) if 0<=k<=n else 0
results=[]
for p in range(21,151):
    c=[(p-1)*(1000*k+95*(p-k)-500*(p*P(p,k)+k*P(p-1,k-1)+(p-k)*P(p-1,k)))-1120*k*(p-k) for k in range(p+1)]
    results.append(split(c))
print('scalar',sum(n for n,d in results),max(d for n,d in results))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
a=[95,-215,1120]
c=mul(mul(a,a),[1,300,-300])
c[1]-=10**6
print('tail',split([sum(c[i]*comb(k,i)*(60//comb(6,i)) for i in range(k+1)) for k in range(7)]))
def adj(t):
    a,b,c,d,e,f=[F(i*j,i+j-1)+t/F(i+j+1)+1+t/3 for i,j in [(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]]
    return [[d*f-e*e,c*e-b*f,b*e-c*d],[c*e-b*f,a*f-c*c,b*c-a*e],[b*e-c*d,b*c-a*e,a*d-b*b]]

def boxes(t):
    a=adj(t)
    c,b,h=[12600*x for x in a[0]]
    assert (c,b,h)==(3570+1316*t+50*t*t,-7560-3180*t-140*t*t,4200+1855*t+91*t*t)
    assert b*b-4*c*h==1400*t**4+40376*t**3+325000*t*t-516600*t-2822400
    ll,lh=subdivide(bern(a))
    low,mixed=subdivide(ll)
    _,high=subdivide(lh)
    # First split is in y. Columns in the mixed box start at y=0.
    return [x for mat in [low,high] for row in mat for x in row]+[x for row in mixed for x in row[1:]]
L,M,R=map(boxes,[F(3),F(61,20),F(31,10)])
assert all(min(l,r,2*m-(l+r)/2)>0 for l,m,r in zip(L,M,R))
print('cubic',3*len(L))
witness=inverse(3,F(3),F(5,2))
assert sum(x*F(7,8)**i for i,x in enumerate(witness[0]))==F(-1645,135536)
