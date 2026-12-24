# Supported targets for the Darses model

## Abstract

Unit-supported targets approach a finite fractional-reciprocal combination with positive and strictly decreasing distances to the successive half-line spans.

Work in real L²(0,∞) for Lebesgue measure. Let e_k(t)={1/(kt)} for k≥1 and let V_j=span(e_1,…,e_j) for every natural j, with V_0={0}. The target family supplies the strict Gram comparison and product limit in Darses's question.

**Theorem 1.1 (The supported subspace).**

Lean statement: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.mem_supported_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/DarsesSupportedTargets.mem_supported_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real half-line L² vector belongs to the supported subspace exactly when it vanishes almost everywhere outside (0,1). The subspace is complete because it is the kernel of the continuous restriction to the complement of (0,1).

**Definition 1.2 (The finite target).**

Lean statement: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.q`

*Formalization.* `D5/S3/Observer/Hilbert/DarsesSupportedTargets.q` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The half-line vector q is e_1−2e_2. The two terms cancel for t>1, so q belongs to the supported subspace. On (1/2,1) it equals −1 almost everywhere.

**Theorem 1.3 (The second span contains the limiting target).**

Lean statement: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.q_mem_shell`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/DarsesSupportedTargets.q_mem_shell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vector q belongs to V_2 and lies outside V_1. Indeed, a multiple of e_1 equal to q would have to vanish on the tail and hence have coefficient zero, which is impossible on (1/2,1). In particular its distance to the closed subspace V_1 is positive.

**Theorem 1.4 (Each new dilation enlarges the span).**

Lean statement: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.generator_not_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/DarsesSupportedTargets.generator_not_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural j, e_(j+1) lies outside V_j. A real dependence would give a complex dependence of the same actual half-line vectors, excluded by injectivity of finite fractional-reciprocal synthesis.

**Theorem 1.5 (Supported approximants converge to q).**

Lean statement: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.targets_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/DarsesSupportedTargets.targets_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is a chosen sequence f_m in the supported subspace whose images in real L²(0,∞) converge in norm to q. The construction selects f_m at distance less than 1/(m+1) from q.

**Theorem 1.6 (Every step strictly decreases distance).**

Lean statement: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.targets_squaredDistance`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/DarsesSupportedTargets.targets_squaredDistance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sébastien Darses (2026). *Study GRH via pNB (S’il vous plaît)*. DOI: [10.48550/arXiv.2612.18792](https://doi.org/10.48550/arXiv.2612.18792). URL: <https://arxiv.org/abs/2612.18792v1>.

*Commentary.*

For every pair of natural numbers m and j, d(f_m,V_j)²>0 and d(f_m,V_(j+1))²<d(f_m,V_j)² in the full half-line space. In the supported subspace, the preimages of the finite spans and the kernels of the pairings against the new orthogonal directions are proper closed subspaces. The new directions have nonzero restrictions to (0,1). By the Baire theorem their countable union has dense complement. Avoiding the spans makes the distances positive, and the nonzero pairing makes orthogonal projection onto the next span strictly improve the distance.

**Theorem 1.7 (The finite target has nonzero Mellin integral under RH).**

Lean statement: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.mellin_integral_ne_zero_of_RH`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/DarsesSupportedTargets.mellin_integral_ne_zero_of_RH` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given hRH of type RiemannHypothesis and s with 1/2<Re(s)<1, the integral of q(t)t^(s−1) on (0,1) is nonzero. The fractional-reciprocal Mellin identity and linearity give (2(1/2)^s−1) ζ(s)/s, where 2(1/2)^s=2^(1−s) has modulus greater than one. The supplied hRH excludes ζ(s)=0 there. The Darses model supplies hRH using the frozen riemannHypothesis from D5.S3.Zeros.GRH for condition (4).

## References

- Truth anchor: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.generator_not_mem`
- Truth anchor: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.mellin_integral_ne_zero_of_RH`
- Truth anchor: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.mem_supported_iff`
- Truth anchor: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.q`
- Truth anchor: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.q_mem_shell`
- Truth anchor: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.targets_squaredDistance`
- Truth anchor: `D5/S3/Observer/Hilbert/DarsesSupportedTargets.targets_tendsto`
- Dependency: [D5/S3/Constants/InnerProducts/FractionalReciprocalInnerProduct](../../Constants/InnerProducts/FractionalReciprocalInnerProduct.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanFiniteSynthesisInjective](NymanFiniteSynthesisInjective.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanUnitIntervalMellin](NymanUnitIntervalMellin.md)
