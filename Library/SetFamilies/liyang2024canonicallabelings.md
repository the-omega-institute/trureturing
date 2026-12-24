---
bibkey: liyang2024canonicallabelings
authors: Ziqing Li, Yan Yang
year: 2024
title: "Bounds for DP Color Function and Canonical Labelings"
doi: 10.1007/s00373-024-02794-5
url: https://arxiv.org/abs/2210.06000v4
claim: "A full m-fold cover of a unicyclic graph on n vertices with a cycle on g vertices has (m-1)^n + (-1)^g (m-t-1)(m-1)^(n-g) colorings, where t counts the non-identity pairs on one cycle edge in a canonical labeling of the remaining tree."
strata_touched:
  - D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges
license: citation-only
triage: anchor
---

# Li and Yang on colorings of full covers of unicyclic graphs

## Verified locator

Theorem 3.9 says that a full m-fold cover of a unicyclic graph, with a cycle on g ≥ 3 vertices and m ≥ 2, has a canonical labeling if its number of colorings equals the chromatic polynomial. The proof on p. 15 removes a cycle edge uv, labels the cover of the remaining tree canonically, and lets t be the number of pairs (i,j) with i ≠ j in the matching on uv. It displays the number of colorings of the cover as (m-1)^n + (-1)^g (m-t-1)(m-1)^(n-g). The locators refer to version 4 of the arXiv text. The journal text was not compared. [Versioned record](https://arxiv.org/abs/2210.06000v4) · [Proof of Theorem 3.9](https://arxiv.org/pdf/2210.06000v4#page=15) · [Published version](https://doi.org/10.1007/s00373-024-02794-5)

## Formal scope

For the cycle itself, n = g, and the displayed number is (m-1)^n + (-1)^n (m-t-1). A canonical labeling of the path turns the permutations on its edges into identities, so the matching on the last edge becomes the composite of all permutations around the cycle, up to conjugation and inversion. It has m - t fixed points. The displayed number is therefore the Lean total count with every edge broken, a permutation on every edge, and n ≥ 3.

The paper does not state a count for a prescribed set of broken edges, a count with a prescribed label at a node, the cases of one and two nodes, or the count for maps that are not bijective.
