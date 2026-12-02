---
bibkey: cameron2013randomgraph
authors: Peter J. Cameron
year: 2013
title: The random graph
doi: null
url: https://arxiv.org/abs/1301.7544
claim: Section 1.2 gives the binary-digit construction of the Rado graph on the natural numbers and attributes it to Rado.
strata_touched:
  - D5/S3/Topology/Separation/CameronVinodKumar
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Topology/cameron2013randomgraph -->

# The random graph

## Verified locator

URL: https://arxiv.org/abs/1301.7544

[Section 1.2, PDF page 3 of arXiv v1](https://arxiv.org/pdf/1301.7544v1#page=3) describes the graph
on the natural numbers in which two vertices are adjacent when either
vertex indexes a set bit of the other. Cameron credits Rado for the construction.
For distinct vertices only the larger can have a set bit indexed by the smaller.
This is the adjacency rule used by `binaryRado`.
