---
bibkey: abdolimasinan2026vertexweighted
authors: Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani
year: 2026
title: "Vertex-Weighted Graph Burning: Bounds and Algorithms"
doi: null
url: https://arxiv.org/abs/2612.02839v1
claim: "Definition 2.1 specifies first activation, positive transmission delays, concurrent source choice and transmission, and completion by activation."
strata_touched:
  - D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation
license: citation-only
triage: anchor
---

# Vertex-weighted activation and transmission

## Verified locators

- In Definition 2.1 a source is an optional choice among vertices inactive at the start of its round. First activation at round \(t\) schedules the vertex's transmission for round \(t+w(v)\). The minimum legal completion round uses activation of every vertex. [Version 1, p. 3](https://arxiv.org/pdf/2612.02839v1#page=3)
- Section 3 states Conjecture 3.3 and gives the multiplicative bound of Theorem 3.6 when \(w_{\max}=o(n)\). Corollary B.3 gives the exact ceiling for graphs with a Hamiltonian path. [Version 1](https://arxiv.org/abs/2612.02839v1)

For constant \(w(v)=W\), a walk of length \(d\) from a round-\(i\) source contributes by round \(i+Wd\). The model admits a vertex reached by a transmission in the same round as its source choice, provided it was inactive at the start of that round.
