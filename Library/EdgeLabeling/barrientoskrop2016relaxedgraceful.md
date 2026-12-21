---
bibkey: barrientoskrop2016relaxedgraceful
authors: Christian Barrientos and Elliot Krop
year: 2016
title: Improved Bounds for Relaxed Graceful Trees
doi: 10.48550/arXiv.1402.0196
url: https://arxiv.org/abs/1402.0196v3
claim: "Theorem 2.2 constructs range-relaxed graceful labelings from left-layered trees. Theorem 2.4 bounds the largest label for a lobster by (3m − d)/2."
strata_touched:
  - D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation
license: citation-only
triage: anchor
---

## Verified locator

- DOI https://doi.org/10.48550/arXiv.1402.0196
- URL https://arxiv.org/abs/1402.0196v3
- Section 2, printed pages 3–7.

## Left-layered representation

Section 2 roots the tree at a leaf on a diameter path. Siblings are
ordered by increasing descendant height, then decreasing degree, with
arbitrary order for tied siblings. Their descendants inherit the order
on each level. To compute `ex_j`, find the first consecutive pair on level
`j` at distance greater than two. Take the left vertex’s parent and count
the vertices to its right on level `j − 1`.
If there is no such pair, the excess is zero.
[Versioned definition](https://arxiv.org/pdf/1402.0196v3#page=4)

## Label intervals

Theorem 2.2, printed pages 5–7, labels the levels of the bottom level's
parity upward, with descending labels across each level. Starting at
zero, the base increases by the previous level's size and excess.
Their total size plus excess is `B`. For the remaining levels the
upper endpoint is `B` plus the cumulative size and excess through the
current level, minus one. The labels within each such level ascend
left to right, and the lower endpoint comes from the required interval
length. Theorem 2.4, printed page 7, gives the lobster bound `(3m − d)/2`.
[Versioned construction](https://arxiv.org/pdf/1402.0196v3#page=5)
