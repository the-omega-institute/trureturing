---
bibkey: prizmic2026wienerregular
authors: Mark Vladimir Prizmic
year: 2026
title: "A cubic counterexample to the minimum-diameter conjecture for the Wiener index of regular graphs"
doi: 10.48550/arXiv.2612.04745
url: https://arxiv.org/abs/2612.04745v1
claim: "Question 7.1 asks whether a Wiener minimizer in every finite simple connected regular graph class can be attained at diameter at most one above the minimum feasible diameter."
strata_touched:
  - D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Bound
  - D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness
  - D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40
license: citation-only
triage: anchor
---

# Prizmic: Wiener minima of regular graphs

## Verified locator

DOI: 10.48550/arXiv.2612.04745

Source: https://arxiv.org/abs/2612.04745v1

Version 1, 2 December 2026. Section 2 specifies finite simple connected graphs. Section 1 defines the Wiener index as the sum of shortest-path distances over unordered distinct pairs. Section 7, Question 7.1, page 9 asks whether a Wiener minimizer for every feasible regular order and degree is attained at diameter at most one above the minimum feasible diameter.

## Finite order-40 row

The formalized row fixes cubic graphs on 40 vertices. The supplied witness has diameter 5 and Wiener index 2474. The proof gives Wiener index at least 2496 for every graph in the class with diameter at least 7, so every global minimizer has diameter at most 6. Identifying the minimum feasible diameter as 5 uses the external diameter-four exclusion for cubic graphs of order 40, which follows from the degree–diameter cap of 38 for maximum degree 3 and diameter at most 4. Prizmic cites the bound in Theorem 1.3 and Remark 6.3. See also the [degree–diameter survey, p. 23](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS14/pdf#page=23) and [Buset’s paper](https://doi.org/10.1016/S0166-218X(99)00204-8). The finite row is settled while the general Question 7.1 and the exact order-40 minimum remain open.

## Scope

The declarations use Mathlib shortest-path distance on `SimpleGraph (Fin 40)`. The witness certificate is an explicit finite adjacency and distance table. The universal bound applies at every girth and assumes cubic regularity and diameter at least 7. The diameter threshold implies connectedness.
