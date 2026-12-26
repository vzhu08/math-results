"""Integer Darboux certificate for inverted unit squares. No external dependencies."""

N = 256
S = 10**12


def position(t):
    i, u = divmod(t, N)
    return ((u, 0), (N, u), (N-u, N), (0, N-u))[i % 4]


points = [position(t) for t in range(4*N+1)]


def check_box(a, b, d, e):
    # (-a,-d) is nearest, (-b,-e) farthest, to every boundary point.
    sums = [0]
    for (x,y),(u,v) in zip(points,points[1:]):
        r = min((x+a)**2,(u+a)**2) + (min(y,v)+d)**2
        sums.append(sums[-1] + ((S+r-1)//r if r else S*10**6))
    perimeter = sums[-1]

    def data(i,j):
        x,y = points[i]
        u,v = points[j]
        x,u = min(x,u),max(x,u)
        y,v = min(y,v),max(y,v)
        low = max(0,x+a,-u-a)**2 + (y+d)**2
        high = max((x+b)**2,(u+b)**2) + (v+e)**2
        return x,u,y,v,low,high

    def pair(i,j,k,l):
        x,u,y,v,lo,hi = data(i,j)
        X,U,Y,V,LO,HI = data(k,l)
        # The first side is the only one with an interior singularity.
        if a < 0 and j <= N and hi*144 <= N*N:
            return True
        if j == k or (i == 0 and l == 4*N):
            if 2*hi*HI*100 < 29**2 * min(lo,LO)**2:
                return True
        dist = max(x-U,X-u,0)**2 + max(y-V,Y-v,0)**2
        walk = min(sums[l]-sums[i], perimeter+sums[j]-sums[k])
        if walk**2 * hi * HI * 100 < dist * (29*S)**2:
            return True
        if j-i == 1:
            return False
        m,n = (i+j)//2,(k+l)//2
        return (pair(i,m,k,n) and pair(i,m,n,l)
                and pair(m,j,k,n) and pair(m,j,n,l))

    return all(pair(i*N,(i+1)*N,j*N,(j+1)*N)
               for i in range(4) for j in range(i+1,4))


def verify(a,b,d,e):
    if check_box(a,b,d,e):
        return 1
    if max(b-a,e-d) <= 1:
        raise ArithmeticError((a,b,d,e))
    if b-a > e-d:
        mid=(a+b)//2
        return verify(a,mid,d,e)+verify(mid,b,d,e)
    mid=(d+e)//2
    return verify(a,b,d,mid)+verify(a,b,mid,e)


if __name__ == "__main__":
    print("center",verify(-N//2,-N//2,0,8*N),flush=True)
    print("side",verify(31*N//64,8*N,0,8*N),flush=True)
