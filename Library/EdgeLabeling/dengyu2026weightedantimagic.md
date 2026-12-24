---
bibkey: dengyu2026weightedantimagic
authors: Kecai Deng; Xiaowei Yu
year: 2026
title: Weighted antimagic labelings of graphs of minimum degree at least seven
doi: 10.48550/arXiv.2612.08507
url: https://arxiv.org/pdf/2612.08507v1#page=3
claim: "Conjecture 1.3 asks whether every finite simple graph of minimum degree at least three is weighted-0-antimagic."
strata_touched:
  - D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic
license: citation-only
triage: anchor
---

# Deng–Yu weighted antimagic labelings

## Verified locator

[DOI](https://doi.org/10.48550/arXiv.2612.08507) · [arXiv v1, page 3](https://arxiv.org/pdf/2612.08507v1#page=3) · [Weighted-0-antimagic definition, page 2](https://arxiv.org/pdf/2612.08507v1#page=2)

Section 1 on page 2 defines weighted-0-antimagicness using every prescribed real vertex weighting, a bijection to the consecutive labels from 1 to the number of edges, and pairwise distinct weighted incident sums. The same section explains the reduction from real to integer weights by flooring.

Conjecture 1.3 on page 3 asks for this property for every finite simple graph of minimum degree at least three. Theorem 1.2 establishes the property at minimum degree at least seven. The source of the exact cube target is [issue #43913](https://github.com/the-omega-institute/trureturing/issues/43913).

The cube's twelve unordered edges and eight vertices give the fixed instance in the accompanying Lean result. The source screen covered the v1 paper, the weighted spanning-subgraph and minimum-degree results it cites, and indexed citing work. Literature completeness is ASSUMED-UNVERIFIED.
