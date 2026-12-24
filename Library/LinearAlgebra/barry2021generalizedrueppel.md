---
bibkey: barry2021generalizedrueppel
authors: Paul Barry
year: 2021
title: "Conjectures and results on some generalized Rueppel sequences"
doi: 10.48550/arXiv.2107.00442
url: https://arxiv.org/abs/2107.00442v2
claim: "Conjecture 10 asserts that the Hankel transform of the coefficients of 1 − x/r(x²) repeats 1, −1, −1, 0."
strata_touched:
  - D5/S3/Combinatorics/Hankel/BarryConjecture10
license: citation-only
triage: anchor
---

# Barry's inverse Rueppel Hankel transform

Paul Barry, *Conjectures and results on some generalized Rueppel sequences*,
arXiv:2107.00442v2 (4 July 2021). [Versioned source](https://arxiv.org/abs/2107.00442v2)

## Verified locator

[DOI 10.48550/arXiv.2107.00442](https://doi.org/10.48550/arXiv.2107.00442) · [Versioned source](https://arxiv.org/abs/2107.00442v2)

Section 1, printed and PDF page 2, gives
$r(x)=\sum_{k\ge 0}x^{2^k-1}$ and uses determinants with row and column indices
from $0$ through $n$ for the Hankel transform. Section 3, Example 9 on page 6,
introduces $1-x/r(x^2)$ and lists its first Hankel determinants. Conjecture 10
on page 7 asserts that the sequence repeats $1,-1,-1,0$.
[Introduction](https://arxiv.org/pdf/2107.00442v2#page=2) · [Example 9](https://arxiv.org/pdf/2107.00442v2#page=6) · [Conjecture 10](https://arxiv.org/pdf/2107.00442v2#page=7)

## Formal scope

The coefficient of $r$ at index $j$ is one exactly when $j=2^k-1$ for some
natural $k$. Its constant term is therefore one. The quotient in Barry's
series denotes multiplication by the reciprocal in $\mathbb Z[[X]]$.
The formal determinant has size $n+1$ for each $n\in\mathbb N$, and the
four residues of $n$ give $1,-1,-1,0$ in order.

Cigler's Theorems 1.1 and 2.1 give integer sign evaluations for the
ordinary and once-shifted Rueppel determinants. For the twice-shifted
determinants, §3.2, equation (3.6) and the formula following it on pp. 19–20,
give $d(2k,2)=(-1)^k$ and $d(2k+1,2)=0$ for $k\ge 0$.
Here $d(m,2)=\det(a_{i+j+2})_{0\le i,j<m}$, where $a_j=[X^j]r(X)$
and $d(0,2)=1$. Squaring gives the shift-two identity used in Barry's proof.
[Cigler v2, §3.2](https://arxiv.org/pdf/1803.05164v2#page=19) ·
[Cigler, Theorems 1.1 and 2.1](../Eigenstructure/cigler2018curious.md)
