---
slug: prizmic-2026-question-7-1-cubic-order-42
bibkey: prizmic2026wienerregular
doi: 10.48550/arXiv.2612.04745
url: https://arxiv.org/pdf/2612.04745v1#page=9
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.question_7_1_order42
---

# Prizmic Question 7.1 at cubic order 42

## Problem

> Is the minimum Wiener index of r-regular graphs on n vertices always attained at diameter at most one more than the minimum possible diameter?

This dossier fixes degree 3 and order 42. The Lean class `InClass` consists of connected simple graphs on `Fin 42` with every vertex of degree 3. The Wiener index sums shortest-path distances over unordered distinct pairs. A global minimizer may tie with other graphs in the class. The registered event is the existence of a global minimizer of diameter at most 6. [Prizmic v1, Question 7.1](https://arxiv.org/pdf/2612.04745v1#page=9) · [Library note](../Library/EdgeLabeling/prizmic2026wienerregular.md) · [Preregistration #40718](https://github.com/the-omega-institute/trureturing/issues/40718)

## Motivation

Prizmic’s cubic order-36 example shows that minimizing the Wiener index can require a diameter above the least feasible diameter. Question 7.1 allows one additional unit of diameter.

## Gap

The registered event requires a witness to make the class nonempty and a comparison with all graphs of diameter at least 7. The exact Question 7.1 statement also requires a bound on the least feasible diameter.

## Route

For a cubic graph of diameter at least 7, positive diameter implies connectedness. The caps on ball sizes at radii 0 through 3 are $1,4,10,22$. Their sum is 37, so each distance row has baseline $4\cdot42-37=131$. The ordered Wiener sum is 5502 plus the ball deficits and the positive distance excess above 4. For two centres at distance at least 7, let $q$ be the shortfall of their combined distance-two layer sizes from 12. Their radius-two balls are disjoint. The cross-ball excess in both orientations is at least $72-2q$, and their centre deficits contribute at least $4q$. Thus $2W\ge5502+72$, giving $W\ge2787$. This bound applies at every girth. [Universal bound](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.md)

The graph6 witness has diameter 5 and Wiener index 2783. Its adjacency lists and distance certificate establish connectedness, cubic regularity, and the exact shortest-path sum. The class therefore attains a least natural Wiener value. Every minimizer has $W\le2783$, so the strict comparison $2783<2787$ forces its diameter to be at most 6. [Witness](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.md) · [Comparison](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.md)

The radius-three ball cap of 22 excludes diameters at most 3. Buset’s published cap of 38 vertices for maximum degree 3 and diameter at most 4 excludes diameter 4, and the witness attains diameter 5. Lean proves `minimumDiameter = 5` under the explicit premise `∀ G : SimpleGraph (Fin 42), InClass G → G.diam ≠ 4`. The same premise appears in the Question 7.1 endpoint. [Buset](https://doi.org/10.1016/S0166-218X(99)00204-8) · [Degree–diameter survey, p. 23](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS14/pdf#page=23)

## Falsifier

A failure of the registered event would force every global minimizer to have diameter at least 7. The explicit value 2783 and universal bound 2787 exclude this.

## Evidence

The Lean declaration `exists_wiener_minimizer_diam_le_six` proves the registered event, and `diam_le_six_of_isWienerMinimizer` bounds all global minimizers. The typed resolution `question_7_1_order42` expresses the finite question in terms of the least feasible diameter and retains the published exclusion as a hypothesis. [Formal comparison](../Blueprint/D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.md)

## Triage

The registered event is proved. The cubic order-42 instance of Question 7.1 follows using Buset’s bound. The exact order-42 Wiener minimum and which of diameters 5 and 6 occur among minimizers remain undetermined by this proof.

## ASSUMED-UNVERIFIED

Buset’s cap enters as a literature result. Publication priority for the exact order-42 comparison has not been independently verified.
