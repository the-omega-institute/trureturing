---
bibkey: cohenmuscomusco2017ridgeleverage
authors: Michael B. Cohen, Cameron Musco, and Christopher Musco
year: 2017
title: Input Sparsity Time Low-Rank Approximation via Ridge Leverage Score Sampling
doi: 10.1137/1.9781611974782.115
url: https://arxiv.org/pdf/1511.07263
claim: Equation (6) defines the ridge leverage score of a column using the pseudoinverse of its regularized Gram operator.
strata_touched:
  - D5/S3/QuantumBounds/Designs/RetainedBlockLeverage
license: citation-only
triage: anchor
---

# Ridge leverage scores

Equation (6) defines a column's score from its quadratic form under the pseudoinverse of the regularized Gram operator. The sum-of-scores proof in Lemma 4 writes the sum as a trace with a spectral decomposition. That lemma chooses the regularization from the tail singular values.

The Lean bounds use regularization one. They compare a block query with the sum of the corresponding column scores, then bound the omitted contribution. The retained-block and equality results are established in the repository.

## Verified locator

- [Preprint equation (6), PDF page 7](https://arxiv.org/pdf/1511.07263#page=7)
- [Published article](https://doi.org/10.1137/1.9781611974782.115)
