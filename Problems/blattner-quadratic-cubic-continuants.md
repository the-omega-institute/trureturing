---
slug: blattner-quadratic-cubic-continuants
bibkey: blattner2026nilpotenttridiagonal
doi: 10.48550/arXiv.2611.28952
url: https://arxiv.org/pdf/2611.28952v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture.result
---

# Blattner Conjecture 5.3

## Problem

> Let $m=2^K-1$ with $K\ge4$. Then there are exactly $3\cdot2^{K-1}$ sequences $s\in\{-1,1\}^{m-1}$ with $\deg D_s=2$, and none with $\deg D_s=3$. In particular, the eigenvalue zero of $T_m(u)$ never has multiplicity $m-6$.

[Marcel Blattner, arXiv:2611.28952v1, Conjecture 5.3, p. 13](https://arxiv.org/pdf/2611.28952v1#page=13)

| Source clause | Lean counterpart |
| --- | --- |
| $m=2^K-1$ and $K\ge 4$ | Natural parameter `K` with hypothesis `4 ≤ K` |
| Ordered signs | `SignWord K = Fin (2^K-2) → Bool`. Each Boolean value independently selects one of the two signs at that position. |
| $D_0=D_1=1$, $D_j=D_{j-1}+s_{j-1} X D_{j-2}$ | `signed s 0` uses zero-based edges. Entry `i` in Lean is paper entry $i+1$. The polynomial for the full word uses $2^K-1$ vertices. |
| Exactly $3\cdot2^{K-1}$ quadratic words | `Nat.card` of the subtype of words with degree two |
| No cubic word | Every `w : SignWord K` has degree different from three |
| Zero multiplicity differs from $m-6$ | `rootMultiplicity 0` of the characteristic polynomial of the matrix with zero diagonal, superdiagonal $u$ and subdiagonal $-u$ |

For each word, `entry` sends the sign $1$ to $1$ and $-1$ to the imaginary unit $i$. Squaring recovers the sign. This coordinatewise encoding covers all $u\in\{1,i\}^{m-1}$. The integer matching polynomial has constant term one. The identity for the reversed characteristic polynomial yields the algebraic multiplicity $m-2\deg D_s$. [Matrix definitions and recurrence, §5](https://arxiv.org/pdf/2611.28952v1#page=11)

## Motivation

Table 1 gives counts 24, 48 and 96 at $K=4,5,6$, with no cubic word at these levels. The conjecture quantifies over every $K\ge4$. [Table 1](https://arxiv.org/pdf/2611.28952v1#page=13)

## Gap

The preregistered screen found only arXiv v1, no indexed citing works in OpenAlex and no matching settlement in the repository and issue indexes it searched. [Preregistration #43713](https://github.com/the-omega-institute/trureturing/issues/43713)

## Route

1. Decode low-degree continuants into eight residues modulo four and recover the reflected sign comparisons.
2. At degree two, the zero label and the two quadratic labels each contribute $2^{K-1}$. Pair cancellation and the reflected spectral bounds give the ordered-fold bijections for the quadratic labels.
3. For cubic exclusion, use the modular coefficient checkers at the boundary levels. The uniform affine row obstruction excludes the four cubic labels. Constant and nonordinary quadratic labels admit separate eliminations. In the remaining ordinary fold, the zero-defect case has degree at most two and the nonzero-defect case contradicts the trace and spectral bounds.
4. Relate the characteristic polynomial to the matching polynomial by diagonal conjugation and decimation. The degree-to-multiplicity formula transfers the cubic exclusion.

## Falsifier

A dyadic level $K\ge4$ with a different quadratic count, an ordered word of degree three, or a paper matrix with zero multiplicity $m-6$ would contradict the corresponding clause.

## Evidence

`D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture.result` states the three clauses together. Its two degree claims use the integer matching polynomial, and the matrix claim uses algebraic root multiplicity over $\mathbb C$.

## Triage

The admission basis is `open-problem-resolution`, with the full source target preregistered in [#43713](https://github.com/the-omega-institute/trureturing/issues/43713). Boundary checkers discharge obligations in the unbounded cubic argument.

## ASSUMED-UNVERIFIED

Worldwide priority and completeness of the preregistered literature screen remain unverified.
