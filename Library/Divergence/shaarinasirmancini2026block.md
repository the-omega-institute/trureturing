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
\((1,1,2,3)\) is feasible. The argument gives a complete test for a binary qutrit measurement.
[Classification and proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#block-unbiased-ranks-with-one-binary-qutrit-measurement)

A further classification allows arbitrary outcome counts when one
qutrit measurement is uniformly rank two. Each normalized rank-two
effect on that side has spectrum (2,1,0) whenever the other side
contains rank two. A full opposing effect then fixes a common
eigenvalue-one line. On its orthogonal plane, an odd number of opposing
Bloch directions forces an integer cancellation constraint, which
excludes the boundary with one full-rank effect and exactly one more
rank-one effect than rank-two effects. The proof supplies constructions
for every allowed profile, including when the opposing ranks use only
one and three. The source question remains open for general mixed
profiles on both sides.
[Uniform rank-two classification](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#qutrit-block-unbiasedness-with-uniform-rank-two)


For two qutrit profiles in ranks one and two, the fractions p and q
of rank-two outcomes satisfy pq≤1/2 and 3(p+q)−pq≥1. At the upper
equality, each genuinely mixed pair splits along a common line into
mutually unbiased qubit frames. If each side has exactly one rank-one
effect and at least three outcomes, the only admissible rank-two
counts are two and three, in either order. The lower equality reduces
to two centered unit tight frames with a precise cross-overlap equation.
A real triangle and compatible three- and four-vector blocks settle
this boundary whenever one side has exactly three rank-one effects.
The proof also constructs a family in the strict interior, which
includes the profile (3,1) of rank-one and rank-two counts on both sides.
The general interior count question remains open.
[Mixed-rank proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#mixed-rank-one-and-rank-two-qutrit-outcomes)

At the lower boundary, a first side with five rank-one effects admits
every profile whose opposing rank-one count is a multiple of three.
A five-vector centered tight frame is compatible with a repeated
triangle. When the opposing count is indivisible by three, the
opposing frame must be supported on exactly four rays. The count pair
(5,1) and (14,3) cannot occur, since each of its two possible four-ray
multiplicity patterns is excluded. An exact integer interval certificate
controls all roots in the (4,4,4,2) pattern.
[Proof](../../Blueprint/D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.md#five-rank-one-effects-on-the-qutrit-lower-boundary) · [Lean request and verifier](https://github.com/the-omega-institute/trureturing-requests/issues/1239)
