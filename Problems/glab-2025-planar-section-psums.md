---
slug: glab-2025-planar-section-psums
bibkey: glabpruswisniowski2025achievement
doi: null
url: https://arxiv.org/abs/2512.17285v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/KulaPlanarSectionRefutation.result
---

# Planar achievement sections as sets of P-sums

## Problem

Problem 26 of Głąb–Prus-Wiśniowski's survey asks whether every vertical
section of a planar achievement set is a set of $P$-sums.
Question 6.1 of Kula–Nowakowski asks whether there exist absolutely
convergent real series whose planar achievement set has a horizontal
zero section that fails to be a set of $P$-sums. Its affirmative answer
gives a counterexample to the survey's universal assertion by coordinate
swap.
[Problem 26](https://arxiv.org/html/2512.17285v1#Thmproblem26) ·
[Question 6.1](https://arxiv.org/html/2312.08155v1#S6.Thmtheorem1)

### Formal reading

| Source clause | Lean representation |
| --- | --- |
| Absolutely convergent coordinate series | Separate summability of $\lvert x_n\rvert$ and $\lvert y_n\rvert$ for real sequences indexed by natural numbers. |
| Planar achievement set | Both coordinates are actual `HasSum` values indexed by the same arbitrary subset of the natural numbers. |
| Every vertical section | All real $c$ and the set $\{z:(c,z)\in E(x,y)\}$. |
| Set of $P$-sums | A fixed finite real alphabet $P$ and real coefficients $a_n$ with $\sum_n\lvert a_n\rvert<\infty$ and $\lvert a_n\rvert\ge\lvert a_{n+1}\rvert>0$. The set consists of all actual sums $\sum_n d_n a_n$ with independent choices $d_n\in P$. |

The closed `claim` quantifies over all absolutely summable coordinate
sequences and real section levels. The endpoint `result : ¬ claim`
refutes this universal proposition. The construction also gives the
horizontal zero section asked for in Question 6.1.

## Motivation

In one dimension, every set of $P$-sums with at least two distinct
digits and nonzero summable coefficients is perfect. A planar section
can introduce constraints linking the selections across coordinates.

## Gap

The horizontal zero section $\{0\}\cup[1,2]$ is infinite and has
an isolated point. Interchanging coordinates gives the same vertical
zero section.

## Route

Put $q_n=2^{-(n+1)}$ for $n\ge0$. Prepend $(1,-1)$ to the successive
pairs $(q_n,q_n)$ and $(0,q_n)$. Both coordinate sequences are absolutely
summable. With the head omitted, vanishing of the second coordinate
forces the first coordinate to vanish. With the head included, the
first coordinate lies in $[1,2]$. Every value in that interval is
realized by choosing exactly one member of each dyadic pair using a
binary expansion of its offset from one.

This section is also a direct consequence of the authors' linear-image
property in §3 applied to their Example 1(b) with $n=m=1$, using
$F(u,v)=(v,2u+v)$. See the planar source note for the section computation.

The absence of isolated points for the source's nontrivial $P$-sum
sets is Nymann–Sáenz, Theorem 2.3, p. 308. Their single-digit
perturbation argument requires two distinct digits. The Lean proof
allows arbitrary coefficient order and zero coefficients. A presentation
of both zero and one forces two distinct digits. Arbitrarily late
nonzero coefficients then allow a changed digit giving a nonzero sum
of absolute value less than one. If coefficients eventually vanish,
the finite set of digit patterns gives only finitely many sums.

## Falsifier

A failure of either inclusion in the actual section equality, the
convergence or the digit obstruction would invalidate the counterexample.

## Evidence

`D5/S3/Topology/Measures/KulaPlanarSectionRefutation.result` gives the
closed negation of the universal survey proposition. The consumed
private `horizontal_section` proof establishes the exact horizontal
witness including both endpoints, and `vertical_swap` transports the
same subsets.

[Lean source](../D5/S3/Topology/Measures/KulaPlanarSectionRefutation.lean) ·
[Planar source note](../Library/Analysis/kulanowakowski2024planar.md) ·
[Survey note](../Library/Topology/glabpruswisniowski2025achievement.md) ·
[Nymann–Sáenz note](../Library/Analysis/nymannsaenz1997psums.md) ·
[Issue #45378](https://github.com/the-omega-institute/trureturing/issues/45378)

## Triage

The witness refutes the universal vertical-section assertion even at
level zero. It gives an affirmative answer to Question 6.1 in the
original horizontal orientation. The proof combines a planar section
calculation with the separate obstruction for independent digit sums.

## ASSUMED-UNVERIFIED

Broader publication priority is unverified. The section construction
and the perfectness argument have the published antecedents cited above.
