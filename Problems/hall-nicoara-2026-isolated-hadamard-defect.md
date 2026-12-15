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

## Motivation

The existing entrywise defect module relates the Hadamard condition to the
scalar defect equations and row Gram identity. A zero dephased tangent space
suffices for local isolation. The converse asks whether a first-order solution
can survive the linearized equations while every nearby dephased matrix is
excluded.

## Gap

The review leaves the positive-defect existence question open. Hall and
Nicoară settle it in Theorem 1.1. Their order-thirteen matrix and integer
tangent supply the concrete inputs. The existing repository theorem gives
the entrywise condition. It does not give an isolated matrix with a nonzero
tangent. The missing formal step is to use an exact second-order obstruction
to convert the rank computation into isolation.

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

## Falsifier

A failure of unit modulus, row orthogonality, dephasing, or any tangent
equation would invalidate the displayed candidate. A sequence of distinct
dephased Hadamard matrices converging entrywise to the displayed matrix would
refute isolation of that candidate. The local contradiction uses its
nonzero quadratic coefficient on the entire one-dimensional tangent line.

## Evidence

The theorem `HallNicoaraIsolatedDefect.result` gives the existence claim
under the same finite sums, dephasing and entrywise neighborhood condition as
the Lean4Human proposition. The exponent data and tangent come from equations
(4.1) and (4.2). The modular calculation checks nonzero pivots of a square
minor of order 143. The direct row-equation functional takes value minus
4368 on the squared tangent differences.
[Research issue](https://github.com/the-omega-institute/trureturing/issues/44432)

## Triage

The review poses an existence question and the cited later paper provides a
written affirmative answer. The Lean statement proves that same existence
claim and serves as the result imported by the frozen Lean4Human target.

## ASSUMED-UNVERIFIED

The bounded search covered the review, the fixed Hall–Nicoară edition,
pinned Mathlib and the repository at the recorded baseline. Priority
beyond these sources remains unverified.
