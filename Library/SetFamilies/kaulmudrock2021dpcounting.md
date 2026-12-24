---
bibkey: kaulmudrock2021dpcounting
authors: Hemanshu Kaul, Jeffrey A. Mudrock
year: 2021
title: "On the chromatic polynomial and counting DP-colorings of graphs"
doi: 10.1016/j.aam.2020.102131
url: https://arxiv.org/abs/1904.07697
claim: "The minimum number of DP-colorings of a unicyclic graph over all m-fold covers equals the chromatic polynomial for an odd cycle and (m-1)^n - (m-1)^(n-2k-2) for a cycle on 2k+2 vertices."
strata_touched:
  - D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges
license: citation-only
triage: anchor
---

# Kaul and Mudrock on counting DP-colorings

## Verified locator

Section 1.3 defines the DP color function P_DP(G,m) as the minimum, over all m-fold covers of G, of the number of colorings of the cover. Theorem 11 gives it for a unicyclic graph on n vertices. It equals the chromatic polynomial when the cycle has odd length, and it equals (m-1)^n - (m-1)^(n-2k-2) for m ≥ 2 when the cycle has 2k+2 vertices. Lemma 22 says that, among the proper colorings of a graph with the edge uv deleted, those with prescribed colors at u and v number r when the two colors agree and t when they differ. Lemma 23 uses this to bound the number of colorings of a cover from below and gives a cover attaining the bound. The locators refer to the arXiv text. [Preprint](https://arxiv.org/abs/1904.07697) · [Published version](https://doi.org/10.1016/j.aam.2020.102131)

## Formal scope

A family of permutations σ_i of an m-element set on the edges of a cycle is an m-fold cover whose matchings are perfect. A labelling that breaks every edge is a coloring of that cover. The Lean count with every edge broken is therefore the number of colorings of one such cover, as a function of the number of fixed points of the composite of the permutations. For a cycle with n = 2k+2 vertices and no fixed point it gives (m-1)^n - 1, the value of Theorem 11(ii). For an odd cycle and m fixed points it gives the chromatic polynomial.

The paper states the minimum over all covers and does not state the count for a prescribed permutation family. Li and Yang state it for every full cover of a cycle of length at least three, in [liyang2024canonicallabelings](liyang2024canonicallabelings.md). The Lean theorem also prescribes an arbitrary set of broken edges, allows maps that are not bijective, and includes cycles of length one and two, which are outside the simple graphs of the paper.
