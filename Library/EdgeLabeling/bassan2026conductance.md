---
bibkey: bassan2026conductance
authors: Michal Bassan; Dániel G. Simon; Fiona Skerman; Sam Spiro
year: 2026
title: What are the Possible Values of the Conductance of a Graph?
doi: 10.48550/arXiv.2612.13221
url: https://arxiv.org/abs/2612.13221v1
claim: Question 1.7 asks whether graph conductance avoids the open intervals (2/3, 5/7) and (5/7, 3/4).
strata_touched:
  - D5/S3/Combinatorics/Graph/Conductance/LowerInterval
  - D5/S3/Combinatorics/Graph/Conductance/UpperInterval
license: citation-only
triage: anchor
---

# What are the Possible Values of the Conductance of a Graph?

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2612.13221
- URL: https://arxiv.org/abs/2612.13221v1
- Location: §1, Question 1.7, p. 4.

## Scope

Two separate Lean theorems answer the two subproblems of Question 1.7. Both apply to finite simple graphs with at least two vertices and positive degree at every vertex. Each excludes an attained rational conductance minimum in its open interval, with the minimum taken over splits with two nonempty sides.

- The lower theorem excludes `(2/3, 5/7)`. [Lower interval problem](../../Problems/bassan2026-conductance-lower-interval.md) · [Lean theorem](../../D5/S3/Combinatorics/Graph/Conductance/LowerInterval.lean)
- The upper theorem excludes `(5/7, 3/4)`. [Upper interval problem](../../Problems/bassan2026-conductance-upper-interval.md) · [Lean theorem](../../D5/S3/Combinatorics/Graph/Conductance/UpperInterval.lean)
