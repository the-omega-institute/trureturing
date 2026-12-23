---
slug: agyingi-gaba-2026-problem-8-3
bibkey: agyingigaba2026problem83
doi: null
url: https://arxiv.org/html/2611.32417v2#S8.Thmtheorem3
triage: theorem
motivation_gids:
  - D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2
---

# The unbounded Smyth and iteration equivalence

## Problem

> Formulate and prove the analogue of Theorem 6.5 for unbounded q-hyperconvex T₀-quasi-metric spaces, restricting (i), (ii), (iii) to bounded sequences and sets.

The numbered Theorem 6.5 begins with a bounded ambient space and ends with iteration from its least point. [Problem 8.3](https://arxiv.org/html/2611.32417v2#S8.Thmtheorem3) · [Theorem 6.5](https://arxiv.org/html/2611.32417v2#S6.Thmtheorem5)

## Motivation

The exact transfinite stages in Problem 8.2 show that the stage-ω supremum of the ordinary finite iterates in a q-hyperconvex space can fail to be fixed. Problem 8.3 asks which convergence properties ensure an ambient least fixed point when the ordinary iteration has bounded orbit.

## Gap

The whole space can be unbounded. The proof needs ambient suprema for bounded subsets and convergence of bounded left K-Cauchy nets, including nets whose index preorder lacks a countable cofinal subset. Yoneda preservation also needs to account for unbounded initial segments.

## Evidence

Let the space be a possibly unbounded q-hyperconvex T₀ quasi-metric space with finite real-valued distances. Boundedness means a common finite bound on all ordered pairwise distances, equivalently boundedness for the symmetrized metric. The specialization order is $x \le y$ exactly when $d(x,y)=0$. The six conditions are equivalent in each such space.

1. Every bounded increasing sequence converges in the symmetrized metric to its ambient supremum.
2. Every bounded left K-Cauchy net over a nonempty directed preorder converges in that metric.
3. Every nonempty bounded directed subset, viewed as its own net, converges in that metric to its ambient supremum.
4. Every nonexpansive self-map preserves each existing ambient supremum of a nonempty directed subset.
5. Every nonexpansive self-map preserves each existing ambient supremum of an increasing natural sequence.
6. Every nonexpansive self-map preserves Yoneda limits of left K-Cauchy nets over nonempty directed preorders. Preservation restricted to bounded nets is equivalent as well. The unrestricted formulation allows unbounded initial segments.

Under these conditions, for every nonexpansive self-map $T$ and start $a$ with $a \le T(a)$ and bounded orbit $\{T^n(a) \mid n \in \mathbb{N}\}$, the orbit converges in the symmetrized metric to its ambient supremum. This point is the least fixed point among those above $a$. In the bounded setting one can take $a$ to be the least point, which gives the least fixed point of $T$ in the whole space. On the directed real line with distance given by the positive part of the difference, the sequence of natural numbers witnesses failure of ordinary Smyth completeness, while bounded increasing sequences converge. [Source discussion of the real line](https://arxiv.org/html/2611.32417v2#S8.SSx1.p4)

## Route

For each nonempty bounded set, the pointwise supremum of distances to a test point is finite. A compatible family of double balls forces an upper bound whose distance to each test point is at most that supremum. The triangle inequality gives equality and the least upper bound property. Another compatible family gives the copower of any point at any finite nonnegative radius, with distance to a test point given by truncated subtraction. Lean proves both constructions from q-hyperconvexity. [Theorem 3.1](https://arxiv.org/html/2611.32417v2#S3.Thmtheorem1) · [Proposition 3.3](https://arxiv.org/html/2611.32417v2#S3.Thmtheorem3)

As in the proof of Theorem 6.5, for a bounded left K-Cauchy sequence, copowers at dyadically shrinking radii form an increasing sequence within vanishing symmetric distance of a subsequence. Its symmetric limit also attracts the full sequence. If a bounded left K-Cauchy net has reverse gaps of some fixed positive size in every tail, successively choosing points beyond its forward-Cauchy cutoffs gives a bounded left K-Cauchy sequence with persistent reverse gaps. This contradicts the sequential conclusion. The net is therefore symmetric Cauchy. Double balls at a sequence of tail cutoffs with radii tending to zero yield a symmetric limit for the net.

A nonempty directed set with supremum s has a cofinal tail above any chosen member a. The tail has diameter at most d(s,a) and the same supremum. A nonexpansive self-map is monotone, so the image of the tail is cofinal in the whole image. This transfers preservation on bounded directed sets to every existing directed supremum. An increasing sequence with a supremum lies between its first term and that supremum.

If a bounded increasing sequence fails to converge symmetrically to its ambient supremum s, its distances from s have a common positive lower bound δ. The nonexpansive map taking x to the copower of s at radius min(δ,d(s,x)) fixes s and sends the sequence to a single point below and distinct from s. Thus preservation of sequence suprema forces their symmetric convergence.

A left K-Cauchy net with Yoneda limit s has eventually bounded distances to s. Beyond a forward-Cauchy cutoff, the distances from s are bounded by the distance to one fixed tail point plus the Cauchy tolerance. Hence the net has a symmetrically bounded tail. Bounded Smyth completeness gives a symmetric limit for that tail, which agrees with s by uniqueness of Yoneda limits. A nonexpansive map preserves this symmetric limit. In the other direction, the ambient join formula makes every bounded increasing sequence and its nonexpansive image Yoneda convergent to their respective suprema, so bounded Yoneda preservation implies preservation of those suprema.

## Falsifier

A bounded left K-Cauchy net without a symmetric limit in a space satisfying bounded increasing-sequence convergence would separate the first two clauses. The proof excludes this by extracting a bounded sequence with persistent reverse gaps from a net that fails symmetric Cauchyness.

## Triage

The Lean theorem `D5/S3/Topology/QuasiMetric/AgyingiGaba83.problem8_3` establishes the six conditions, the equivalent bounded Yoneda condition and the least fixed point conclusion. The argument uses the double-ball intersection property and finite real-valued distances throughout. The source provides the bounded equivalence, copower argument and bounded join formula. The proof covers arbitrary directed index preorders through reverse-gap extraction and proves the preservation clauses using bounded tails and the explicit clipped copower map.

## ASSUMED-UNVERIFIED

Publication priority beyond the search recorded in the preregistration remains unverified. [Preregistration #38997](https://github.com/the-omega-institute/trureturing/issues/38997)
