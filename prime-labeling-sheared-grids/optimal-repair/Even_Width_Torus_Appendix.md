# Addendum: the exact even-width torus criterion

AI-assisted mathematical research note, 21 December 2026. Companion to *Optimal repair of cyclically sheared grid labelings*. This concerns one explicit labeling, not existence of prime labelings on arbitrary tori. There is no Lean certificate or priority claim.

**Theorem.** Let q≥5 be prime, m=q+1, and let 4≤n≤q+1 be even with n<lpf(2q+1), where lpf is the least prime divisor. Apply the same even-label swaps as in the companion note. The resulting prime labeling of the cylinder C_m □ P_n is a prime labeling of the torus C_m □ C_n if and only if, writing s=n−1,
  
1. lpf(nq+1)>s; and
2. s+lpf(s)>q+1.

**Proof.** The only new edges join the first and last columns. The square case n=q+1 was proved in the companion note: the first condition is equivalent to primality of q(q+1)+1 because q(q+1)+1<(q+1)²; the second is automatic.

Suppose n≤q−1. Index the rows by z=i+1, 1≤z≤m. Without swapping, the seam endpoint labels in order are z and
* z+nq+1 if z≤s;
* z+sq if z>s.

This follows by substituting j=n−1 into the baseline B. In the last column only the original label nq changes (at z=q); all small swap partners are in columns 0 or 1 and n≥4. At z=q the new endpoint is n (or 2(q−1) when n=q−1), coprime to q, the unchanged first endpoint. In the first column a label z is unchanged or becomes qz; only even z≤n can be modified, with z=q−1 never modified.

For z≤s, q cannot divide z+nq+1 because 1≤z≤q−2. Thus every seam in this range passes precisely when gcd(z,nq+1)=1 for every 1≤z≤s, which is condition 1. For z>s and z≠q, the original two labels are coprime exactly when gcd(z,s)=1: z is not divisible by q and gcd(z,z+sq)=gcd(z,sq). The only possible modification to their first label is at z=n. Here multiplying it by q causes no failure because q∤n and z+sq ≡ n (mod q). Thus in this range the only potential obstruction is an integer z>s with gcd(z,s)>1. The smallest such integer is s+lpf(s): gcd(s+h,s)=gcd(h,s), and the smallest positive h sharing a prime factor with s is lpf(s). Because s and lpf(s) are odd, this first obstruction is even, not the exceptional row z=q. No such row occurs if and only if condition 2 holds. ∎

**Direct checks.** For each admitted (q,n), the following independent Python procedure constructs the permutations, checks all m wrap-around pairs by gcd, and compares against the stated test. Use it together with the all-edge certificate in the companion note.

```python
from math import gcd, isqrt

def least(k):
    return next((a for a in range(2, isqrt(k)+1) if k%a==0),k)

def check_even_torus(q,n):
    m=q+1; s=n-1
    perm={}
    def exchange(a,b):
        assert a not in perm and b not in perm
        perm[a],perm[b]=b,a
    for t in range(2,min(n,q-1)+1,2):
        exchange(t*q,t if t<q-1 else 2*t)
    if n>=q: exchange(q*m,2*m)
    def label(i,j):
        b=j*m+(i-j)%m+1
        return perm.get(b,b)
    actual=all(gcd(label(i,0),label(i,n-1))==1 for i in range(m))
    pred=(least(n*q+1)>s and s+least(s)>q+1)
    assert actual==pred,(q,n,pred,actual)
    return actual

total=passing=0
for q in range(5,1501,2):
    if least(q)!=q: continue
    for n in range(4,min(q+2,least(2*q+1)),2):
        total+=1; passing+=check_even_torus(q,n)
print(total,passing)
```
