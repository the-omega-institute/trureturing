---
bibkey: caofu2026negative
authors: Ying Cao, Houshan Fu
year: 2026
title: "Negative edge correlation in complete bipartite graphs"
doi: 10.48550/arXiv.2610.36749
url: https://arxiv.org/abs/2610.36749v1
claim: "The proof of Lemma 3.2 evaluates each fixed-forest signed fibre by vertex roots, opposite-arc edge roots, and the tree Euler characteristic."
strata_touched:
  - D5/S3/Combinatorics/Graph/ForestFibres/SignedForestFibre
license: citation-only
triage: anchor
---

# Cao and Fu: signed forest fibres

The source is arXiv:2610.36749v1, Lemma 3.2 and its proof.
The paper is distributed under CC BY 4.0. This note paraphrases the fixed-forest argument.

For a fixed forest whose components contain at most one marked vertex, a component
with a mark has a unique orientation towards that marked sink and contributes one.
An unmarked tree contributes one for each vertex root and minus one for each
unordered edge root with opposite arcs. Its total contribution is the number of
vertices minus the number of edges, which equals one. The component contributions
multiply. Two distinct marks in one component are incompatible with a covered
successor map.

`SignedForestFibre.signedMass_forest` proves this fibre identity for every finite
acyclic simple graph and every marked set, including the empty carrier. Its fibre
consists of actual Option-valued functions with unrestricted indegree. The theorem
does not assert the full bipartite enumeration or negative edge correlation.

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2610.36749
- Source version: https://arxiv.org/abs/2610.36749v1
