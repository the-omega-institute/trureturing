---
slug: hall-nicoara-2026-isolated-hadamard-defect
bibkey: hallnicoara2026isolatedhadamard
doi: 10.48550/arXiv.2611.20136
url: https://arxiv.org/abs/2611.20136v2
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Tomography/MUB/ComplexHadamardEntrywiseDefect.isComplexHadamard_iff_scalarDefect_and_rowGram
---

# An isolated complex Hadamard matrix with positive defect

## Problem

Does a dephased complex Hadamard matrix of positive order have both a nonzero
dephased first-order tangent and an isolated point in the space of dephased
complex Hadamard matrices? The entries have modulus one, the rows are
orthogonal and the first row and column consist of ones.
[McNulty and Weigert, Appendix B](https://arxiv.org/pdf/2410.23997v2#page=102)

## Route

Use Hall and Nicoară’s order-thirteen matrix and their integral tangent. A
modulo-101 computation proves that the real linear map of dephased row
equations has one-dimensional kernel. A real linear combination of the row
equations cancels the linear term and is nonzero on the quadratic variation of
the generator. Compactness of the normalized chords of distinct nearby
Hadamard matrices would produce a nonzero dephased tangent on which the
quadratic combination vanishes. The one-dimensional kernel and the nonzero
quadratic coefficient rule this out.
[Hall and Nicoară, Theorem 1.1 and Proposition 4.1](https://arxiv.org/abs/2611.20136v2)

## Evidence

The theorem `HallNicoaraIsolatedDefect.result` gives the existence claim
under the same finite sums, dephasing and entrywise neighborhood condition as
the Lean4Human proposition. The exponent data and tangent come from equations
(4.1) and (4.2). The modular calculation checks nonzero pivots of a square
minor of order 143. The direct row-equation functional takes value minus
4368 on the squared tangent differences.
[Research issue](https://github.com/the-omega-institute/trureturing/issues/44432)
