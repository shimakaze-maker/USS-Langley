# The bond-two qubit span and its boundary conditions

[English paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Exact rank verification](verify.py)

For a chain of $n$ qubits, use the same two complex $2\times2$ matrices $X,Y$ at every site. Each binary word $w$ has amplitude $\operatorname{tr}(B X_w)$, where $X_w$ is the ordered matrix product and $B$ is the boundary matrix. The Left to Solve question asks for the dimension $d_n$ of the complex linear span as all three matrices vary. [Problem](https://lefttosolve.com/p/oeis-a271480) · [OEIS A271480](https://oeis.org/A271480)

$$
d_n=\frac{2n^4+8n^3+4n^2+88n+93+3(-1)^n}{96}.
$$

The total dimension formula appears in Example 3.4 of Tim Seynnaeve’s paper. Our note gives a direct proof from the matrices, derives the recurrence, and counts dimensions by Hamming weight and spin. [Seynnaeve](https://arxiv.org/abs/2212.13806)

## Fixing the boundary

A single rank-one projector $B=E_{11}$ generates the full span at every chain length. A nonzero traceless boundary, such as $B=E_{12}$, retains asymptotically **three quarters** of the dimension. For $n\ge1$ the exact loss is the coefficient of $z^n$ in

$$
\frac{z^4}{(1-z)^2(1-z^2)^3}.
$$

At four sites the loss is one dimension. The corresponding amplitude relation comes from $[X,Y]^2$, which is scalar for every pair of $2\times2$ matrices. The proof uses the classical description of the center of the generic matrix algebra. [Formanek, Halpin and Li](https://doi.org/10.1016/0021-8693(81)90130-7)

## Reproduce the checks

Run `python3 verify.py` from this directory with Python 3.9 or later. It expands matrix words in eight independent variables, computes ranks by exact integer elimination, and checks every Hamming-weight sector through eight sites. At eight sites the ranks for variable $B$, fixed $E_{11}$, and fixed $E_{12}$ are $139,139,119$. Run `latexmk -pdf paper.tex` to rebuild the paper with TeX Live.
