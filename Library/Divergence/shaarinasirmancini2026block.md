---
bibkey: shaarinasirmancini2026block
authors: Jesni Shamsul Shaari, Rinie N. M. Nasir, Stefano Mancini
year: 2026
title: Entropic Uncertainty Relations from Representations in Bases and Frames
doi: null
url: https://arxiv.org/abs/2612.01263v1
claim: Section V asks which rank profiles can support block mutually unbiased POVM pairs.
strata_touched:
  - D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility
license: citation-only
triage: anchor
---

# Block mutually unbiased POVM ranks

Definition 10 and Corollary 14 describe the maximal rank, common
singular value condition on the blocks of the POVM overlap. Section V
asks which prescribed rank profiles admit such pairs. For two binary
measurements the answer in any finite dimension is either uniform
full-rank effects, or a projective binary measurement paired with a
two-block contraction whose saturated singular values determine the
common nullity. A direct projection-compression argument fixes all
parameters and provides both necessity and attainability.

In dimension two the proof classifies arbitrary outcome counts. Both
measurements having a mixture of rank-one and full-rank effects is
impossible. The other cases are governed by cancellation of unit Bloch
vectors, and by parity when the two measurement families must use
orthogonal Bloch subspaces. All rank profiles here describe nonzero
effects. These results classify when the source's rank bound on the
entropic constant is attained in the two stated sectors.
[Source §IV.2](https://arxiv.org/html/2612.01263v1#S4.SS2) · [Open question](https://arxiv.org/html/2612.01263v1#S5) · [Proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#block-unbiased-ranks-for-binary-povms-and-qubits) · [Lean request #1239](https://github.com/the-omega-institute/trureturing-requests/issues/1239)

For arbitrary finite dimension, full-rank effects on both sides force
an entirely full-rank measurement on at least one side. Its opposing
rank profiles are exactly the ranks of projections summing to a scalar
identity. For an unequal binary profile \(a<b\), an opposing effect of
rank at least \(b\) forces complementary projections and all opposing
ranks at least \(b\). Zero-sum families of rectangular contractions
realize every such profile with three or more opposing outcomes.

In complex dimension three, the classification covers any opposing
outcome count once one measurement is binary. The \((2,2)\) branch
depends on exact simultaneous cancellation across the three matrix
off-diagonals. For example, \((1,1,3)\) is excluded and
\((1,1,2,3)\) is feasible. The argument leaves the general rank-profile
question open for two nonbinary qutrit measurements.
[Classification and proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#block-unbiased-ranks-with-one-binary-qutrit-measurement)
