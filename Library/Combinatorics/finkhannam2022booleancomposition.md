---
bibkey: finkhannam2022booleancomposition
authors: Thomas M. A. Fink and Ryan Hannam
year: 2022
title: 'Biological logics are restricted'
doi: 10.48550/arXiv.2109.12551
url: https://arxiv.org/abs/2109.12551v2
claim: For a fixed grouping of disjoint Boolean input blocks, the exact number of scalar Boolean compositions is the sum over active groups of the product of the oriented split counts and the number of outer tables sensitive to every active bit.
strata_touched:
  - D5/S3/Observer/Separation/FixedBlockBoolean
license: citation-only
triage: anchor
---

# Fixed-block Boolean composition

Equations (1) and (2) of [arXiv:2109.12551v2](https://arxiv.org/pdf/2109.12551v2) give the essential scalar Boolean table count and the distinct composition count. The derivation in the Methods section uses the active-block product in equation (3), sums over active subsets in equation (4), and groups by cardinality in equation (5). Each block is a full Boolean cube of the specified dimension. The outer table is scalar Boolean-valued.

The Lean formalization uses arbitrary nonempty block types with chosen reference inputs and an arbitrary output type. In each active block, it recovers the two classes from agreement in every context. The oriented splits and essential outer table give an equivalence before any finite cardinalities are taken. The paper's Boolean-output formula is the specialization to Boolean cube blocks and a two-element output type.

The contextual equivalence in the Lean proof is the cofactor equivalence of
Ashenhurst–Curtis decomposition. In a fixed bound/free partition the distinct
output columns are exactly its classes. The local criterion applies separately
at each specified block, testing all assignments to the other blocks.
[To SAT or Not to SAT: Ashenhurst Decomposition in a Large Scale, §2](https://cecs.uci.edu/~papers/iccad08/PDFs/Papers/01B.2.pdf)

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2109.12551
- Source: https://arxiv.org/abs/2109.12551v2
- Equations (1) and (2) on PDF page 2 and Methods equations (3)–(5) on PDF page 5.
