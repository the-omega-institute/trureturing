---
bibkey: santra2026cliquefree
authors: Kamal Santra
year: 2026
title: "Clique-free partitions of square-free and diamond-free graphs"
doi: null
url: https://arxiv.org/html/2612.04413v1
claim: "Section 11 asks whether excluding an induced five-clique chain suffices for the clique lower bound for generalized list coloring in square- and diamond-free graphs."
strata_touched:
  - D5/S3/Combinatorics/Graph/Coloring/TwoListColoring
license: citation-only
triage: anchor
---

<!-- GID: D5/L/TriangleFreeGraphs/santra2026cliquefree -->

# Clique-free partitions of square-free and diamond-free graphs

## Verified locator

[arXiv:2612.04413v1, §11, second paragraph](https://arxiv.org/html/2612.04413v1#S11)
asks whether, for every integer `r ≥ 3`, the list parameter
`ch_r` attains the clique lower bound
`⌈ω(G)/(r−1)⌉` in square- and diamond-free graphs with
no induced chain of five `r`-cliques. The list parameter forbids a
monochromatic `r`-clique. Section 6.2 defines the chain with a single
shared vertex between consecutive cliques and no further intersections
or adjacencies. Theorem 11 gives equality with induced five-cycles
also excluded.

## Scope of the formal reduction

For `r = ω(G) = 3`, the target upper bound asks for a choice from
every assignment of two-element lists that makes all triangles
nonmonochromatic. Lean uses the family of all three-cliques of the same
ambient graph and keeps the three exclusions as induced-subgraph
conditions. There is no added exclusion of five-cycles. The
equivalence reduces this upper bound to ordinary two-coloring on
equal-list layers and list-coloring of selected triangle subfamilies
with strict surplus. Both obligations remain part of the question.
