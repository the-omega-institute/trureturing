---
bibkey: pan2026permanentalbruhat
authors: Sihong Pan, Mark Skandera, Jiayuan Wang
year: 2026
title: "Permanental Inequalities, Unit Interval Orders, and Bruhat-Increasing Maps"
doi: 10.48550/arXiv.2610.04809
url: https://arxiv.org/abs/2610.04809v2
claim: "Conjecture 10.1 compares the three closed-interval principal permanents with the three modulo-three principal permanents of a naturally labeled unit interval order."
strata_touched:
  - D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks
license: citation-only
triage: anchor
---

# Pan, Skandera and Wang on three principal permanent blocks

## Verified locator

<https://doi.org/10.48550/arXiv.2610.04809>

<https://arxiv.org/abs/2610.04809v2>

<https://arxiv.org/pdf/2610.04809v2>

Conjecture 10.1 appears on printed page 62. Section 2, pp. 3–4,
describes the matrix class and gives the canonical labeling in Algorithm 2.2.
[§2, pp. 3–4](https://arxiv.org/pdf/2610.04809v2#page=3) · [Conjecture 10.1](https://arxiv.org/pdf/2610.04809v2#page=62)

## Matrix class and labeling

The paper's class $\mathcal A_n$ consists of $0/1$ matrices whose columns
are weakly increasing downwards, whose rows are weakly decreasing to the right,
and whose entries on and below the diagonal are one. Consequently row $i$ has
ones in columns $1$ through $b_i$ for a nondecreasing sequence
$i\le b_i\le n$. Conversely, these bounds and the row-prefix rule give all
three defining matrix properties. The bijection with unit interval orders
uses the labeling from Algorithm 2.2, which orders elements by the
difference between their predecessor and successor counts in the paper's
order convention.
[§2 matrix class](https://arxiv.org/pdf/2610.04809v2#page=3) · [Algorithm 2.2](https://arxiv.org/pdf/2610.04809v2#page=4)

## Conjecture 10.1

For $R_r=\{i\in[1,n]:i\equiv r\pmod 3\}$ and
$p(S)=\operatorname{per}(A_{S,S})$, the conjecture asserts

$$
p(R_0)p(R_1)p(R_2)\le p([1,h_1])p([h_1,h_2])p([h_2,n])
\qquad(1\le h_1<h_2\le n).
$$

Both endpoints are shared. The case $h_2=n$ has a singleton final
interval. The permanent of the empty principal submatrix is one, as
needed for $R_0$ at $n=2$.
[Conjecture 10.1](https://arxiv.org/pdf/2610.04809v2#page=62)

## Related statements

Theorem 6.4 compares products for residue classes modulo consecutive
integers. Theorem 9.11 compares parity with a disjoint initial split
for real totally nonnegative matrices. The latter is the scope of the
existing local all-split result.
[Theorem 6.4, §6](https://arxiv.org/pdf/2610.04809v2) · [Theorem 9.11](https://arxiv.org/pdf/2610.04809v2#page=61) · [All-split dossier](../../Problems/psw-all-split-permanental-inequality.md)
