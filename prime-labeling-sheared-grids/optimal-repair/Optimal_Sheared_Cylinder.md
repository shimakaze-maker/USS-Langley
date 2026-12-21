# Optimal repair of cyclically sheared grid labelings
**Research note · @shimakaze-maker · 21 December 2026 · AI-assisted (GPT-6.2 Astra); not formally verified in Lean or peer reviewed.**

## What this proves (and what it does not)
A prime labeling is a bijection from the vertices to the integers from 1 to their number, with coprime labels at adjacent vertices. Existence for ordinary planar grids is already the subject of [Serraj's 2026 preprint](https://arxiv.org/abs/2612.12601) and [accepted Lean PR 170862](https://github.com/lefttosolve2/open-math-agents/pull/170862). The result below is instead an exact distance to the set of prime labelings, **from a specified baseline**, and applies even after closing the row direction into a cylinder. It improves the earlier [sheared construction](https://github.com/shimakaze-maker/USS-Langley/tree/main/prime-labeling-sheared-grids). No claim of historical priority or of a universal cylindrical theorem is made.

## Theorem 1. Exact minimum number of repairs
Let q be prime, q ≥ 5, m = q+1, and 1 ≤ n ≤ q+1. Rows are numbered 0,…,q and columns 0,…,n−1. Put
> B(i,j) = jm + ((i−j) mod m) + 1,  L = floor(mn/q) = n + 1_{n≥q},  d = floor(L/2).

If n is smaller than the least prime divisor of 2q+1, the fewest arbitrary label transpositions which take B to a prime labeling on either P_m □ P_n or C_m □ P_n is **d**. The fewest changed vertices is **2d**. Here the cylinder closes each column by an edge from row q to row 0, and a transposition can exchange any two vertices. One recipe attains both optima on both graphs, changing only even labels.

**Construction.** For every even t with 2 ≤ t ≤ min(n,q−1), exchange tq with t, except that for t=q−1 exchange tq with 2t. If n≥q, also exchange q(q+1) with 2(q+1). All numbers denote original label values.

**Proof.** Each column of B is a cyclic rotation of a block of m consecutive integers, and B(i,j) has parity i+j+1. The multiples tq are located at (q−1,t−1) for 1 ≤ t ≤ min(n,q), then at (q−2,q−1) for t=q+1 and (q−2,q) for t=q+2 when those columns are present. This exhausts the L multiples. In order of increasing t these vertices form a path. Other than the consecutive pairs on this path, no two such vertices are adjacent (also not on the cylinder seam).

Vertical neighbors, including the extra seam, differ by 1 or q. Horizontal neighbors differ by q except for the pair from (j,j) to (j,j+1): these labels are jm+1 and (j+2)m, with gcd equal to gcd(j+2,2q+1), because gcd(jm+1,m)=1 and jm+1 ≡ 1−2m modulo j+2. Since q is prime, all failures on edges of difference q are between q-multiples. Thus under the stated n restriction the path comprises exactly the bad edges.

The swaps have distinct labels in range: the tq sources and extra q(q+1) are distinct multiples of q; the partners t<q−1, 2(q−1) and 2(q+1) are distinct nonmultiples of q. Each source and each partner is even, so no two modified sites are adjacent. It is therefore enough to check their **original** neighbors:
* At tq, with t as in the recipe, the neighbors where present are tq−1, tq+1, (t−1)q, (t+1)q. All are odd and coprime to t, so either replacement t or 2t works.
* The original site of t for t<q−1 is (t−1,0). Its neighbors t−1,t+1,q+t are coprime to tq: the first two are consecutive to t and strictly between 0 and q, while q+t is coprime to both t and q.
* For t=q−1, the site of 2t is (q−3,1). Its neighbors where present are 2t−1,2t+1,t−1,3t+1, each coprime to t and congruent modulo q to −3,−1,−2,−2, respectively. Since q≥5 they are coprime to tq.
* If n≥q, let y=q(q+1). Its site is (q−2,q−1); its neighbors among y−1,y−q,y−(2q+1),y+q are all odd and congruent to ±1 modulo m. All are coprime to 2m. The site of 2m is (0,1), whose neighbors where present are 1,q+2,3q+2 and on the cylinder seam 2q+1. Each is coprime to y, since it is a unit modulo m and not divisible by q. This last seam is the only extra cylindrical edge with an altered endpoint.
  
Every even-indexed member of the path of multiples has been exchanged with a nonmultiple. This repairs all its edges. Unchanged good edges stay good, and the local checks give coprimality on all modified edges.

For optimality take the d disjoint consecutive pairs at indices (1,2),(3,4),… on the path. In any prime labeling at least one original site in each pair no longer carries a q-multiple. Since **all** multiples initially occupied this path, its number of q-multiples drops by at least d, which a single transposition can decrease by at most one. The displaced multiples must now occupy ≥d changed sites outside the path, giving a Hamming lower bound of 2d. Our construction makes d disjoint swaps, so both lower bounds are attained. ∎

## Theorem 2. Exact residual obstruction for the recipe
For every permitted row count and every 1 ≤ n ≤ q+1, even without the least-prime-factor condition, precisely the diagonal edges (j,j)–(j,j+1) with gcd(j+2,2q+1)>1 remain bad after applying the recipe. In particular it succeeds **if and only if** n is smaller than the least prime divisor of 2q+1. This is a criterion for *this particular recipe*, not an impossibility result for the grid.

**Proof.** The local calculations above require only q≥5, not the least-prime-factor condition; every modified edge ends good. Every initially bad edge not on the multiple path was one of the indicated diagonal edges. Its odd endpoint jm+1 is never changed, and the only multiples of m among the exchanged labels are 2m and qm: for tq with t≤q−1, m cannot divide tq because gcd(q,m)=1; for 2(q−1), divisibility by m would imply m divides 4, whereas m≥6. The cases j+2=2 and j+2=q both have gcd 1 with 2q+1. Thus no indicated bad edge is modified. ∎

## Corollary. When the same square labeling closes into a torus
If n=q+1 and both q and 2q+1 are prime, the same labeling is prime on C_(q+1) □ C_(q+1) if and only if D=q(q+1)+1 is prime. This is a criterion for the specified labeling, not a necessary condition for existence of a different prime labeling.

**Proof.** Only the extra edges joining the first and last columns need checking. Let z=i+1. For z≤q the last-column value is D+z; none of the last-column labels is swapped. The first-column value is z except when z is even and 2≤z≤q−3, in which case it is qz. For z=q+1 the seam pair is (q+1,D), always coprime. If D is prime, gcd(z,D+z)=1. For the modified z the extra factor q causes no problem because D+z ≡ z+1 (mod q), and z≤q−3. Conversely, if D is composite its least prime divisor p is odd and at most q, since D<(q+1)². At z=p the first label is unchanged, and p divides D+p, giving a bad seam edge. ∎

## Checks and limitations
For the 12×12 grid (q=11), the baseline has 12 bad edges and the minimum is 6 swaps; the previous formula used 7. For 510×510 (q=509), the minimum is 255 swaps, including when the cylinder seam is imposed. Attached Python 3 code verifies the bijection, number of moved vertices, and exact residual edge set for all widths (including ones predicted to fail), on the cylinder. The lower bounds are mathematical and do not depend on the computed samples. This note makes no claim of a new solution of the original open problem, a Lean certificate, an accepted submission, or points.
