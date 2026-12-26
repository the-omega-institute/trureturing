---
bibkey: gantmacher1959gramian
authors: F. R. Gantmacher
year: 1959
title: The Theory of Matrices, Volume I
doi: null
url: https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gantmacher1.pdf#page=131
claim: "Every vector of a unitary or euclidean space is in exactly one way the sum of a vector of a given finite-dimensional subspace and a vector orthogonal to it, and the squared length of the orthogonal part is a quotient of two Gram determinants, so that a Gram determinant is a product of squared heights."
strata_touched:
  - D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct
license: citation-only
triage: anchor
---

# The Theory of Matrices, Volume I: Gram determinants and projections

## Verified locator

Source: https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gantmacher1.pdf#page=131

Volume I, chapter IX, sections 4 and 5, printed pp. 248-251.

- Section 4, equations (15)-(21), pp. 248-249: for a subspace `S` with basis `x_1, ..., x_m`, every vector `x`
  of a unitary or euclidean space has exactly one decomposition `x = x_S + x_N` with `x_S` in `S` and `x_N`
  orthogonal to `S`. Both parts are given by determinants.
- Section 4, equation (22), p. 250: the square of the length of `x_N` is `G(x_1, ..., x_m, x) / G(x_1, ..., x_m)`,
  where `G` denotes the Gram determinant.
- Section 5, equations (23)-(25), pp. 250-251: the Gram determinant of independent vectors is the product of the
  squared heights and is positive. The Gram determinant of dependent vectors is zero.

Dividing (25) by the product of the squared lengths of the vectors gives the product formula for the relative
squared lengths of the residuals. The Lean statement allows an arbitrary anisotropic symmetric bilinear form over
any field and lists with repeated or zero entries.
