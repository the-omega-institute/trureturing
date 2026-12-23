---
slug: prizmic-2026-question-7-1-cubic-order-40
bibkey: prizmic2026wienerregular
doi: 10.48550/arXiv.2612.04745
url: https://arxiv.org/pdf/2612.04745v1#page=9
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40.question_7_1_order40
---

# Prizmic Question 7.1 at cubic order 40

## Problem

Question 7.1 on page 9 of Mark Vladimir Prizmic’s arXiv v1 gives the following question.

> Is the minimum Wiener index of r-regular graphs on n vertices always attained at diameter at most one more than the minimum possible diameter?

This dossier fixes degree three and order forty. Section 2 uses finite simple connected graphs. Relabeling on `Fin 40` gives that class in Lean through `InClass`, which requires connectedness and degree three at every vertex. The Wiener index sums shortest-path distances over unordered pairs of distinct vertices, counted once by the order on the labels. Global minimization uses weak inequality against every graph in the same class, so ties qualify. The minimum feasible diameter is the least attained diameter in that class. [Prizmic v1](https://arxiv.org/pdf/2612.04745v1#page=9) · [Library note](../Library/EdgeLabeling/prizmic2026wienerregular.md) · [Finite-row preregistration](https://github.com/the-omega-institute/trureturing/issues/40705#issuecomment-7454412780)

## Motivation

Prizmic’s order-36 cubic example shows that minimum Wiener index can require a larger diameter than the minimum feasible diameter. The order-40 row tests whether permitting one extra unit suffices for that class.

## Gap

The strict comparison requires a single feasible witness and a uniform lower bound on cubic graphs with diameter at least seven. The least feasible diameter also requires excluding diameter four.

## Route

For a cubic graph on forty vertices with diameter at least seven, the diameter is nonzero and Mathlib supplies connectedness. The lower bound starts with the ordered Wiener sum of 4920 plus the accumulated ball deficits and the positive excess above distance four. Radius-two balls about a pair at distance at least seven are disjoint. If their second layers have combined deficit $q$ from size twelve, their cross-ball excess is at least $72-2q$ in both orientations, and the centre deficits contribute at least $4q$. This yields $W\ge2496$ at the stated threshold, for every girth. [Bound](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Bound.md)

The explicit witness is connected and cubic, has diameter five, and has Wiener index 2474. The distance certificate identifies its labels with shortest-path distances. Nonemptiness gives an attained least natural Wiener value. Every minimizer has $W\le2474$, and the strict gap $2474<2496$ forces every minimizer to have diameter at most six. [Witness](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.md) · [Comparison](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40.md)

The radius-three ball cap of 22 excludes diameter at most three. Buset’s published cap of 38 vertices for maximum degree three and diameter at most four supplies the diameter-four exclusion. The witness attains diameter five. With the exclusion, Lean proves `minimumDiameter = 5` and the existence of a Wiener minimizer of diameter at most `minimumDiameter + 1`. Both Lean declarations explicitly require `∀ G : SimpleGraph (Fin 40), InClass G → G.diam ≠ 4`. The typed outcome attaches to that conditional statement. [Buset](https://doi.org/10.1016/S0166-218X(99)00204-8) · [Degree–diameter survey, p. 23](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS14/pdf#page=23) · [Prizmic, Theorem 1.3 and Remark 6.3](https://arxiv.org/pdf/2612.04745v1)

## Falsifier

For this finite row a counterexample would require every global Wiener minimizer to have diameter at least seven, once Buset’s exclusion gives the least feasible diameter five. The explicit value 2474 and the universal bound 2496 rule out that possibility.

## Evidence

The Lean endpoint is `question_7_1_order40`. Its premise is the class-wide diameter-four exclusion and its conclusion uses the least feasible diameter in the same class. The unconditional bound on all minimizers is `diam_le_six_of_isWienerMinimizer`. [Formal comparison](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40.md)

## Triage

The cubic order-40 instance is affirmative using Buset’s result. The exact order-40 Wiener minimum, the occurrence of diameters five and six among minimizers, and Question 7.1 over all regular degrees and feasible orders remain open here. Nine four-slot registrations remain unfinished with zero validated bindings. [Audit disclosure](https://github.com/the-omega-institute/trureturing/issues/40705#issuecomment-7455315891)

## ASSUMED-UNVERIFIED

Buset’s cap enters as a literature result. Publication priority for the exact order-40 comparison is unverified beyond the sources recorded in the preregistration.
