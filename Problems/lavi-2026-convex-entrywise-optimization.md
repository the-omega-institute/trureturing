---
slug: lavi-2026-convex-entrywise-optimization
bibkey: lavi2026vectorpacking
doi: 10.48550/arXiv.2612.02539
url: https://arxiv.org/abs/2612.02539v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Convexity/FiniteMajorization.exists_doublyStochastic_mulVec_of_convex_dominates
---

# Sharp convex entrywise maxima for doubly stochastic matrices of bounded rank

## Problem

Yair Lavi, *Vector Packing and Sharp Bounds for Matrices of Bounded Rank*, arXiv:2612.02539v1, closes §6.4, “Limits of balanced-block extremality,” with these two sentences.

> Optimizing general convex entrywise functions and treating all exponents above two calls for an additional reduction. Those questions, together with general divergences, are reserved for a separate treatment.

[Lavi, §6.4, closing paragraph](https://arxiv.org/html/2612.02539v1#S6.SS4.p2) · [DOI](https://doi.org/10.48550/arXiv.2612.02539) · [Problem #41464](https://github.com/the-omega-institute/trureturing/issues/41464)

For integers $1\le r\le n$, let $\mathcal D_{n,r}$ be the set of real $n\times n$ matrices $A=(a_{ij})$ with $a_{ij}\ge0$, every row and column summing to one, and ordinary real matrix rank at most $r$. The objective is $F_f(A)=\sum_{i,j}f(a_{ij})$ for a finite real-valued convex function $f:[0,1]\to\mathbb R$. The power objective uses $f(x)=x^p$ for real $p>2$. General divergences lie outside the scope of these results.

### Attained maxima

Write $J_s$ for the $s\times s$ matrix with every entry equal to $1/s$. For every such $f$,

$$
\max_{A\in\mathcal D_{n,r}} F_f(A)
=
n^2 f(0)+
\max_{\substack{1\le k\le r,\ s_1,\ldots,s_k\in\mathbb Z_{>0}\\
                 s_1+\cdots+s_k=n}}
\ \sum_{\ell=1}^{k} s_\ell^2\bigl(f(1/s_\ell)-f(0)\bigr).
$$

Each partition on the right is realized by $J_{s_1}\oplus\cdots\oplus J_{s_k}$. A maximizing partition therefore gives an attaining matrix. The term $n^2 f(0)$ accounts for the common baseline across all $n^2$ entries, including the off-block zeros.

For every real $p>2$ the formula simplifies to

$$
\max_{A\in\mathcal D_{n,r}}\sum_{i,j}a_{ij}^{p}
= r-1+(n-r+1)^{2-p},
$$

attained by $I_{r-1}\oplus J_{n-r+1}$, with zero singleton blocks when $r=1$. The same formula and witness hold at $p=2$, where the maximum is $r$.

The designated block matrix has entrywise sum $r-1+(n-r+1)^{2-p}$ for every real $p\ne0$, since its off-block zeros contribute zero. At $p=0$, Lean's real power gives $x^0=1$ for every real $x$, including zero, so the sum over the whole matrix is $n^2$. When $r=1$ the displayed expression is $n^2$. When $r>1$ it counts the $r-1$ singleton entries and the $(n-r+1)^2$ entries of the large block, so the off-block entries make the actual sum strictly greater.

### Correspondence with the Lean statements

The paper's size $n$ and rank cap $k$ correspond to Lean's natural numbers `n` and `r`. Its real matrices use `Matrix (Fin n) (Fin n) ℝ`, with `doublyStochastic ℝ (Fin n)` and `A.rank ≤ r`. A labeling `c : Fin n → Fin r` partitions the indices into its nonempty fibers. `LaviBlocks.fiberSize` counts the indices at each label and `LaviBlocks.blockMatrix` places the reciprocal fiber size in each same-fiber entry and zero elsewhere. `LaviResult.fiberObjective` is the centered block expression above, with a zero contribution from unused labels.

| Lean endpoint | Hypotheses and conclusion |
| --- | --- |
| `LaviResult.exists_convex_entrywise_maximizer` | Assumes `1 ≤ r` and `ConvexOn ℝ (Set.Icc 0 1) f` for `f : ℝ → ℝ`. It gives a labeling that maximizes `fiberObjective` over all labelings. Its block matrix is doubly stochastic, has rank at most `r`, attains that score, and dominates the objective of every feasible matrix. For $n\ge1$, passing from labelings to their positive fiber sizes gives the displayed partition maximum. The Lean statement places no upper bound on `r`. |
| `LaviResult.power_sum_le` | Assumes `r ≤ n`, `2 ≤ p` for real `p`, and feasibility of `A`. It proves the power-sum upper bound for every such matrix. |
| `LaviResult.exists_power_sum_eq` | Assumes `1 ≤ r`, `r ≤ n` and `p ≠ 0 ∨ r = 1`. It supplies a labeling with one designated fiber of size `n - r + 1` and all other fibers of size one, and proves feasibility and exact equality for its block matrix. |

## Motivation

Lavi's Eq. (6.11) gives cubic sums $1$ for $J_2\oplus J_2$ and $4/3$ for $J_1\oplus J_3$, both at order four and rank two. The exact maximum explains the second value and determines an attaining block pattern for every size and rank cap above the quadratic exponent. The general formula replaces the matrix optimization by a finite optimization over integer block sizes. [Lavi, Eq. (6.11)](https://arxiv.org/html/2612.02539v1#S6.E11)

The finite Hardy–Littlewood–Pólya theorem `exists_doublyStochastic_mulVec_of_convex_dominates` connects comparison by convex sums of vector entries to doubly stochastic mixing. Here convex sums are optimized over the entries of a doubly stochastic matrix whose rank is constrained. [Finite majorization](../D5/S3/Analytic/Convexity/FiniteMajorization.lean)

## Gap

Lavi's Theorem 6.3 gives the sharp upper bound for powers $1<p\le2$. The column-maximum term in its proof has exponent $p-1$, so the concavity used in Eq. (6.4) gives way to convexity for $p>2$. Section 6.4 identifies the need for a further reduction. [Theorem 6.3](https://arxiv.org/html/2612.02539v1#S6.Thmtheorem3) · [Eq. (6.4)](https://arxiv.org/html/2612.02539v1#S6.E4) · [§6.4](https://arxiv.org/html/2612.02539v1#S6.SS4)

Riazanov and Vyalyi give the row-elimination transformation in §4.1 and use it for mutual information in Theorem 4.1. Lavi's §6.3 remark already combines that elimination with convexity in a channel of fixed input marginal and rounding to a deterministic channel, for a marginal-sensitive mutual-information bound. The present argument uses the same reduction pattern with the perspective of an arbitrary convex entrywise score, then realizes the rounded scores by square doubly stochastic blocks. [Riazanov–Vyalyi, arXiv:1704.06507v1](https://arxiv.org/pdf/1704.06507v1) · [Lavi, §6.3 remark](https://arxiv.org/html/2612.02539v1#Thmremarkx3)

## Route

Set $g(x)=f(x)-f(0)$ and $C_i=\sum_j g(a_{ij})$. Initialize the row weights at $t_i=1$. The column sums of $A$ give $\sum_i t_i a_{ij}=1$ for every $j$. If more than $\operatorname{rank}A$ weights are positive, their rows have a nonzero linear dependence with coefficients $v_i$ supported there. The unit row sums imply $\sum_i v_i=0$, so the coefficients of the dependence have both signs. Orient $v$ so that $\sum_i v_i C_i\ge0$. The update $t\mapsto t+\varepsilon v$ with $\varepsilon=\min_{v_i<0}t_i/(-v_i)$ preserves the weighted column sums, keeps every weight nonnegative, and weakly increases $\sum_i t_i C_i$. It removes at least one positive weight. Iterating leaves at most $\operatorname{rank}A\le r$ positive weights.

On the surviving rows put $Q_{ij}=t_i a_{ij}$. Every column of $Q$ is a probability vector. For a nonnegative row $x$ of mass $m=\sum_j x_j$, set $\Phi_g(x)=m\sum_j g(x_j/m)$ when $m>0$ and $\Phi_g(0)=0$. In a convex combination of rows with positive combined mass, their normalized rows are mixed in proportion to their weighted masses. Applying Jensen's inequality coordinatewise proves convexity of $\Phi_g$, with zero-mass rows contributing zero. Each surviving row of $Q$ has mass $t_i$ and normalizes to the corresponding row of $A$. Consequently $\sum_i\Phi_g(Q_{i,*})=\sum_i t_i C_i\ge F_f(A)-n^2 f(0)$.

Taking products of the column distributions writes $Q$ as a convex combination of matrices having one $1$ in each column and zero elsewhere. Convexity of the sum of row perspectives gives a deterministic assignment with score at least that of $Q$. Its occupied rows partition the columns into groups of sizes $s_1,\ldots,s_k$ with $k\le r$. A group of size $s$ contributes $s^2 g(1/s)$ to the perspective score. Conversely, the square block matrix with these sizes is doubly stochastic and has rank $k$, since its $k$ rank-one blocks act on disjoint coordinates. Its centered entrywise score equals the rounded score. This gives the upper bound for each feasible $A$ and attains the maximum of the finite collection of block scores.

For the powers put $q=2-p\le0$. Each positive block size $s$ contributes $s^q$. For $a,b\ge1$,

$$
a^q+b^q\le 1+(ab)^q\le 1+(a+b-1)^q.
$$

The first inequality follows from $(1-a^q)(1-b^q)\ge0$. The second uses $ab\ge a+b-1>0$ and the nonincreasing power $x^q$ on positive $x$. Repeatedly replacing a pair $(a,b)$ by $(1,a+b-1)$ bounds the sum for $k$ blocks by $k-1+(n-k+1)^q$. This is at most $r-1+(n-r+1)^q$, since $k\le r$ and the power term increases weakly as its positive base decreases. The partition with $r-1$ singletons and block size $n-r+1$ gives equality, including $q=0$.

## Falsifier

A feasible matrix whose score exceeds every allowable block score would refute the convex formula. For the power statement, a feasible matrix exceeding the bound would refute the upper bound. If the designated block matrix failed feasibility or equality, it would refute the claimed attainment by that matrix. When $n=4$, $r=2$ and $p=3$, the bound is $4/3$ and the displayed witness is the $1+3$ block example in Lavi's Eq. (6.11). [Lavi, Eq. (6.11)](https://arxiv.org/html/2612.02539v1#S6.E11)

## Evidence

The Lean module proves the three theorems above using official Mathlib. Each theorem has axiom closure `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](../D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.lean) · [Blueprint Scribe](../Blueprint/D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.scribe.cs) · [Literature note](../Library/LinearAlgebra/lavi2026vectorpacking.md)

## Triage

Theorem. The finite block reduction settles the convex objective on $\mathcal D_{n,r}$ with attainment for every admissible $n,r,f$. The upper-bound and equality endpoints give the sharp closed form for all real $p\ge2$ on that domain.

### What the settlement shows

- **Proved for general convex entrywise objectives.** For integers $1\le r\le n$ and every finite real-valued convex $f$ on $[0,1]$, the maximum of $F_f$ over $\mathcal D_{n,r}$ is attained by a direct sum of at most $r$ uniform doubly stochastic blocks. Row-support reduction and convex rounding give such a block matrix with score at least that of any given feasible matrix. The endpoint `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_convex_entrywise_maximizer` maximizes over labelings, whose nonempty fibers give the partitions in the displayed formula.
- **All real power exponents $p>2$ are settled.** For $1\le r\le n$, the sharp maximum of $\sum_{i,j}a_{ij}^p$ over $\mathcal D_{n,r}$ is $r-1+(n-r+1)^{2-p}$, attained by $I_{r-1}\oplus J_{n-r+1}$. The upper bound is `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.power_sum_le` and attainment is `D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.exists_power_sum_eq`. Both endpoints also cover $p=2$, where the maximum is $r$.
- **General divergences remain open.** This is the remaining question reserved in the closing paragraph of §6.4. [Lavi, §6.4](https://arxiv.org/html/2612.02539v1#S6.SS4.p2)

## ASSUMED-UNVERIFIED

Publication priority remains unverified. The bounded comparison found neither full maximum in Lavi's §§6.2–6.4, in the row-elimination and mutual-information results of Riazanov–Vyalyi, or in Theorem 1.1 of Lavi's separate preprint on the product along a permutation diagonal. [Lavi, §6.4](https://arxiv.org/html/2612.02539v1#S6.SS4) · [Riazanov–Vyalyi](https://arxiv.org/abs/1704.06507v1) · [Lavi, diagonal-product theorem](https://arxiv.org/pdf/2611.01763v1)
