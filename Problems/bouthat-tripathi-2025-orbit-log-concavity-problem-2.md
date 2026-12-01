---
slug: bouthat-tripathi-2025-orbit-log-concavity-problem-2
bibkey: bouthattripathi2025subsetorbits
doi: 10.48550/arXiv.2508.07463
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.result
url: https://arxiv.org/abs/2508.07463v1
---

# Bouthat–Tripathi Problem 2 on global log-concavity

## Problem

In *Number of orbits of k-subsets of permutations*, Bouthat and Tripathi
ask, “Does there exist an integer $N$ such that $B_n(x)$ is log-concave
for all $n\ge N$? If so, what is the smallest such $N$?” The question
quantifies over every real argument of $B_n$.
[Problem 2, p. 16](https://arxiv.org/pdf/2508.07463v1#page=16)

| Source clause | Lean counterpart |
| --- | --- |
| $S_n$ and $k$-element subsets of $S_n$ | `Equiv.Perm (Fin n)` and the subtype of finsets of card $k$. The permutation group has cardinality $m=n!$. |
| $A$ and $A'$ are equivalent iff $A'=gAh$ for some $g,h\in S_n$ | `orbitRel_iff`. The direct-product action sends $a$ to $gah^{-1}$. Inversion ranges over all possible right multipliers. |
| Number of equivalence classes | `T n k` is the natural cardinality of the native orbit quotient. |
| $k_n(x)=\lfloor m/2+x\sqrt{m/4}\rfloor$ | `floorIndex` takes the integer floor of a real expression. |
| $B_n(x)=T(n,k_n(x))/\Lambda_n$ | `normalization` is $\Lambda_n=\binom{m}{\lfloor m/2\rfloor}/m^2$ and `B` divides by that constant at indices in $[m]$. |
| Zero extension for $k\notin[n!]$ in Corollary 1.2 | `B` is zero when its integer index lies outside $1,\ldots,n!$. |
| Integer threshold, all natural $n\ge N$, log-concavity on $\mathbb R$ | `claim : Prop` quantifies over the integer threshold, all qualifying $n$, and all real pairs and strict interior interpolation weights. `result : ¬ claim` refutes the entire existence assertion. |

Section 1.1 and Table 1.1 index the orbit row from $0$ to $m$,
including the unique empty subset at $k=0$. Corollary 1.2 uses
$[m]=\{1,\ldots,m\}$ for the support of $B_n$. Its displayed definition
supplies the denominator $\Lambda_n$. The proof of the corollary also
writes a ratio with denominator $T(n,k_n(0))$, which Theorem 1.1
relates to $\Lambda_n$ asymptotically. The three witness indices
belong to both indexing ranges.
[Definitions and Table 1.1, pp. 1–2](https://arxiv.org/pdf/2508.07463v1#page=2)
· [Corollary 1.2, p. 3](https://arxiv.org/pdf/2508.07463v1#page=3)

## Motivation

The literal global threshold question is settled by the endpoint of
the orbit row. The admission basis is `escape-witness`. The original
preregistration specifies the separation of two unordered pair orbits
by relative permutation order and the transfer to size $n!-2$ by
complementation. The native pair-quotient lower bound supplies the
strict midpoint inequality that refutes Problem 2.
[Preregistered statement and construction](https://github.com/the-omega-institute/trureturing/issues/37170)

## Gap

Corollary 1.3 concerns limits with fixed real parameters. The midpoint
in this proof is $\sqrt{m}-2/\sqrt{m}$, which tends to $+\infty$
as $n$ grows. Restricted forms of log-concavity in a central range
ask a separate question.
[Corollary 1.3, p. 3](https://arxiv.org/pdf/2508.07463v1#page=3)

## Route

For $n\ge3$, put $m=n!$. The full set gives one orbit. The
singletons form one orbit under left translation, and complementation
commutes with every two-sided translation, so $T(n,m-1)=1$ as well.
For an unordered pair $\{a,b\}$ the order of $a^{-1}b$ is
well defined because inversion preserves order. Two-sided translation
conjugates $a^{-1}b$, so its order is constant on the orbit.
Pairing the identity with a transposition or a 3-cycle gives distinct
quotient classes. Their complements give $T(n,m-2)\ge2$. Thus

$$T(n,m-1)^2=1<2\le T(n,m-2)\,T(n,m).$$

The whole discrete row fails log-concavity at $k=m-1$.

Bouthat and Tripathi credit Raghavendra Tripathi, *Some observations on
Erdős matrices*, Linear Algebra and its Applications **708** (2025),
236–251, with both $T(n,2)=p(n)-1$ and complement symmetry. Those
identities already supply these endpoint counts. The Lean proof derives
the needed bounds directly on the orbit quotients.
[Section 1.1 and reference Tri25](https://arxiv.org/pdf/2508.07463v1#page=2)

Let $x_k=(k-m/2)/\sqrt{m/4}$. With $k=m-2,m-1,m$ the three
real arguments are equally spaced and satisfy $k_n(x_k)=k$.
Dividing the strict discrete inequality by $\Lambda_n^2>0$ gives

$$B_n(x_{m-1})^2 < B_n(x_{m-2}) B_n(x_m).$$

Log-concavity at weight $1/2$ requires the reverse inequality, since
the profile is nonnegative. For any $N\in\mathbb Z$ take
$n=\max(3,\max(N,0))$, viewed as a natural number.

## Falsifier

An equality of the two quotient classes distinguished by relative
orders 2 and 3, a wrong floor index at one of the three real points, or
a failed midpoint comparison at those points would invalidate the proof.

## Evidence

At $n=3$ the full orbit row for $k=0,\ldots,6$ is
$(1,1,2,2,2,1,1)$, as in Table 1.1. This attains the uniform
lower bound of two in the discrete inequality. Here
$\Lambda_3=5/9$, so $B_3$ at floor indices $4,5,6$ takes the
values $18/5,9/5,9/5$. The midpoint square is $81/25$ and
the endpoint product is $162/25$.
[Table 1.1, p. 2](https://arxiv.org/pdf/2508.07463v1#page=2)

## Triage

The global claim is refuted by `BouthatTripathiOrbitLogConcavity.result`.
Its source module designates the theorem as the refutation result.

## ASSUMED-UNVERIFIED

Literature completeness and independent priority are unverified. The
preregistration records the bounded search for a prior resolution.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/37170)
