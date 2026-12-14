"""Binary rank obstruction and a three-coordinate transverse example."""
from itertools import combinations,product
def eliminate(a,b,c):
    n=a+b+c
    words=[(sum(1<<i for i in A),sum(1<<j for j in B)) for A in combinations(range(n),a)
            for B in combinations([i for i in range(n) if i not in A],b)]
    rank={w:i for i,w in enumerate(words)}
    def bits(x):
        while x:
            t=x&(-x)
            yield t
            x^=t
    rows={}
    for idx,(A,B) in enumerate(words):
        for i,j,k in product(bits(A),bits(B),bits(((1<<n)-1)^A^B)):
            if i>min(j,k): continue
            row=(1<<idx)|(1<<rank[A^i^j,B^j^k])|(1<<rank[A^i^k,B^j^i])
            while row:
                s=row.bit_length()
                if s in rows: row^=rows[s]
                else:
                    rows[s]=row
                    break
    return len(words), len(rows)

if __name__ == "__main__":
    print("Columns and rank:", eliminate(1,2,3))
    assert eliminate(1,2,3) == (60,60)
    M = ((1,1,0),(1,0,1),(0,1,0))
    for v in product(range(2),repeat=3):
        if any(v):
            w = tuple(sum(x*y for x,y in zip(v,row))%2 for row in M)
            assert any(w) and v != w
    print("Both binary matrices are invertible.")
