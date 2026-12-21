"""Exact repair for sheared cylinders and rectangular grids. Standard-library Python 3.

Usage: python verify_sheared_cylinder.py [max_prime]  (default 73).
Checks all widths, including widths with predicted residual bad edges.
"""
from math import gcd, isqrt
import sys


def lpf(n):
    return next((p for p in range(2, isqrt(n) + 1) if n % p == 0), n)


def check(q, n):
    assert q >= 5 and lpf(q) == q and 1 <= n <= q + 1
    m = q + 1
    L = m*n // q
    tau = {}
    def swap(a,b):
        assert 1 <= a <= m*n and 1 <= b <= m*n and a != b
        assert a not in tau and b not in tau and a%2 == b%2 == 0
        tau[a],tau[b] = b,a
    for t in range(2, min(n,q-1)+1, 2):
        swap(t*q, t if t != q-1 else 2*t)
    if n >= q:
        swap(q*m,2*m)
    assert len(tau) == 2*(L//2)
    base = [[j*m+(i-j)%m+1 for j in range(n)] for i in range(m)]
    grid = [[tau.get(a,a) for a in row] for row in base]
    assert sorted(a for row in grid for a in row)==list(range(1,m*n+1))
    assert sum(a!=b for x,y in zip(grid,base) for a,b in zip(x,y))==len(tau)
    predicted={(j,j,j,j+1) for j in range(n-1) if gcd(j+2,2*q+1)>1}
    bad=set()
    tot=0
    for i in range(m):
        for j in range(n):
            v=((i+1)%m,j)
            for u,k in ([v,(i,j+1)] if j+1<n else [v]):
                tot+=1
                if gcd(grid[i][j],grid[u][k])!=1:
                    bad.add((i,j,u,k))
    assert bad==predicted, (q,n,bad,predicted)
    assert tot==m*(2*n-1)
    if n==m and lpf(2*q+1)==2*q+1:
        D=q*m+1
        closes=all(gcd(row[0],row[-1])==1 for row in grid)
        assert closes == (lpf(D)==D), (q,D)
    return tot,len(tau)//2,len(bad)


if __name__=='__main__':
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 73
    num=total=solved=0
    for q in range(5,limit+1,2):
        if lpf(q)!=q: continue
        for n in range(1,q+2):
            count,swaps,bad=check(q,n)
            num+=1;total+=count;solved+=bad==0
    print(f"{num} grid sizes, {total} cylinder edges; {solved} prime labelings; residuals match in every case")
    for case in [(5,6),(11,12),(509,510)]:
        print("q,n:",case,"(edges, swaps, bad):",check(*case))
