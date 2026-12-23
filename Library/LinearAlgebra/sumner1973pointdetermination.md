---
bibkey: sumner1973pointdetermination
authors: David P. Sumner
year: 1973
title: Point determination in graphs
doi: 10.1016/0012-365X(73)90109-X
url: https://doi.org/10.1016/0012-365X(73)90109-X
claim: Every nonempty finite simple point-determining graph has a vertex whose deletion preserves point determination.
strata_touched:
  - D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning
license: citation-only
triage: anchor
---

# Sumner on point determination

## Verified locator

DOI: https://doi.org/10.1016/0012-365X(73)90109-X

David P. Sumner, *Point determination in graphs*, **Discrete Mathematics**
5(2), 179–187 (1973). The deletion result is the theorem used here.
[DOI record](https://doi.org/10.1016/0012-365X(73)90109-X) ·
[Hell and Hernández-Cruz, §1 and §2, Theorem 1](https://arxiv.org/pdf/1308.0377v1#page=2)

In a finite simple graph, point determination means that the open
neighborhoods of distinct vertices are different. Sumner's deletion
theorem appeared in *Discrete Mathematics* **5**(2), pp. 179–187.
Hell and Hernández-Cruz state the undirected result in §1 and prove their
directed extension in §2, Theorem 1. Applying their theorem to a symmetric
digraph recovers the undirected statement. Iteration gives induced
point-determining graphs of every positive order up to the original order.
[Sumner](https://doi.org/10.1016/0012-365X(73)90109-X) ·
[Hell and Hernández-Cruz, §§1–2](https://arxiv.org/pdf/1308.0377v1#page=2)

The Lean development gives a separate proof of the deletion theorem by
choosing at most one fewer separating neighborhood coordinates than vertices.
The problem dossier gives an adjacency-row proof over the rationals.
[Lean development](../../D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.lean) ·
[Problem dossier](../../Problems/lin-pierson-2025-h-chromatic-spanning-proportion.md)
