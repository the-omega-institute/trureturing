---
bibkey: ayyersingla2019randommotion
authors: Arvind Ayyer and Pooja Singla
year: 2019
title: "Random motion on finite rings, I: commutative rings"
doi: 10.1007/s10468-019-09864-w
url: https://arxiv.org/abs/1605.05089v4
claim: "Section 7 asks why the stationary common denominator splits into linear factors and proposes a product for squarefree moduli."
strata_touched:
  - D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator
  - D5/S3/StatisticalMechanics/AyyerSingla/SquarefreeDenominators
license: citation-only
triage: anchor
---

## Verified locator

[Journal DOI 10.1007/s10468-019-09864-w](https://doi.org/10.1007/s10468-019-09864-w)
and [arXiv version 4](https://arxiv.org/abs/1605.05089v4).

- Section 2 specifies the uniform addition and uniform multiplication chain on a finite commutative ring with identity. The parameter lies in $0<\alpha\le1$. [Section 2](https://arxiv.org/pdf/1605.05089v4#page=3)
- Corollary 2.5 gives the recursion over principal ideals. Its proof is in Section 5. Corollary 5.5 gives the probability of each unit. [Recursion](https://arxiv.org/pdf/1605.05089v4#page=5) · [Proof and unit probability](https://arxiv.org/pdf/1605.05089v4#page=19)
- Section 7 calls the least common denominator of the stationary probabilities the partition function and asks why the denominator splits. The following displayed product is the empirical squarefree formula. [Section 7, page 23](https://arxiv.org/pdf/1605.05089v4#page=23)

## Stationary denominator and normalization

Section 7 states “In all the cases that we have looked at, the partition function factorizes completely in terms of factors linear in $\alpha$. Why this factorization happens is an open question.”

For the distinct prime divisors $K$ of a positive squarefree modulus $m$, put
$m_S=\prod_{p\in S}p$, $u_S=\prod_{p\in S}(p-1)$,
$L_S=m_S-u_S+u_S X$, and $g_S=\gcd(m_S,u_S)$.
Reading the subset sign in Section 7 inclusively, the product uses every nonempty subset, including $K$ when it is nonempty. A strict reading omits the full-set factor and already misses $1+X$ at modulus $2$.
Over $\mathbb Q[X]$ the printed product generates the ideal of common
clearers and has the monic associate $\prod_{S\ne\varnothing}L_S/u_S$.
Over $\mathbb Z[X]$ the positive-leading generator is
$g_K\prod_{S\ne\varnothing} L_S/g_S$.

For $m=30$, the only contents above one occur at $S=\{2,3\}$,
$S=\{2,5\}$, and $S=\{2,3,5\}$. Each is two. The printed product is
therefore four times the positive-leading integral generator. At $m=1$
both products are one, in agreement with the stationary law on the single state.
