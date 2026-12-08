---
bibkey: songzong2026binaryincompressibility
authors: Wei Song, Xiao-Lan Zong
year: 2026
title: Quantum incompressibility with a binary classical reference
doi: null
url: https://arxiv.org/abs/2612.03046v1
claim: "Theorem 1 proves a dimension-independent lower bound on the Holevo information lost by compressing two full-rank signals from dimension 4n to dimension D. Section VI asks for deterministic uniform-gap unitary generators and leaves the reduction-ratio dependence open."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Binary quantum incompressibility

The encoder receives the quantum system of an equiprobable two-state
ensemble. The memory dimension D includes the entire retained output
and the loss is the difference between the input and output Holevo
information. Theorem 1 uses two random-expander generators inside a
four-block construction and gives a loss bounded below by a constant
times (1−D/(4n))². Appendix B gives a sufficient criterion in terms of
a block commutator gap and scalar diagonal blocks of G².
[Theorem 1 and Appendix B](https://arxiv.org/html/2612.03046v1#A2)

An explicit pair works in every n≥3. In odd dimension, a translated
quarter turn and a unit shear implement two Clifford conjugations.
Even words of lengths at most 2, 8, 16 and 24 give the four Margulis
steps. The Margulis estimate therefore controls both signed
Hilbert–Schmidt displacements. In even dimension, a separated phase
and a two-level rotation extend the pair from n−1. The principal block
of one unitary factors as a positive contraction times the old shear.
Its signed displacement and that of its adjoint control the old shear
displacement through the commutator with the squared positive factor.
The rotation also controls the extra diagonal entry.
[Published Margulis gap](https://arxiv.org/html/0710.0651v1#Thmtheorem1)

The original four-block construction uses this pair in the same input
dimension 4n and retains the full-rank spectral bounds for the signals.
The bound has an explicit positive constant independent of n. A qualitative
all-dimensional pair follows also from Bourgain–Gamburd's spectral-gap
theorem and the irreducible representations of SU(2).
[Bourgain–Gamburd, Theorem 1](https://arxiv.org/abs/1108.6264)
[Fourier construction and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1371)

## Sharp dependence on memory dimension

For these signals the best single-copy loss is between
c(1−D/d) and C(1−D/d) bits for uniform positive constants, where
d=4n is the input dimension. This determines the order asked for in
Section VI. The result applies to arbitrary label-blind CPTP encoders.

The entropy Hessian along the segment joining the two inputs integrates
a family of resolvents of left and right multiplication. The drop in
each resolvent quadratic form under encoding equals a weighted sum of
squared Kraus intertwiner defects. A self-adjoint dilation controls the
commutator of the Kraus absolute value with the input resolvent. The
four-block gap gives a uniform bound on that commutator's distance from
zero in terms of the Kraus factor's variance about scalar matrices.
Cauchy–Schwarz on its nonzero singular values bounds the variance below
by a linear fraction of its squared Hilbert–Schmidt norm. Trace
preservation fixes the summed weight of the Kraus factors.

For the upper bound, a pinching keeps a subspace of dimension D−1
and erasure sends its complement to one retained flag. Uniform input
spectral bounds control the pinching cost, and the binary chain rule
controls the flag erasure cost.

Wolff et al. give the antecedent incompressibility result with a quantum
reference. The resolvent representations used here are related to
the monotone metric defects of Gao, Li, Marvian and Rouzé.
[Wolff et al.](https://arxiv.org/abs/2611.28361v1) · [Quantum Fisher information and recoverability](https://arxiv.org/abs/2302.02341)
[Sharp loss theorem and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1371#issuecomment-7377233339)

## Rank constraint after recovery

Haar averaging the operation associated to rank-D orthogonal projections
gives an isotropic channel. Mixing this channel with a replacement
channel yields a map fixing the full-rank signal average and admitting
rank-D Kraus operators. Its fidelity error on the signal pair is
quadratic in the discarded fraction. The map is invertible on the
space of matrices. A channel that factors through memory dimension D
has linear rank at most D². The rank-only recovery relaxation therefore
has sharp quadratic order for the fidelity objective. The direct
Holevo loss estimate also holds for channels with arbitrary output
dimension and rank-D Kraus operators.
[Proof of the relaxation bound](https://github.com/the-omega-institute/trureturing-requests/issues/1371#issuecomment-7376833009)
