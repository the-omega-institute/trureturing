# A localization obstruction for kernel multiplication modules

## Abstract

The mixed-prime integer module is KM, while localization at powers of thirty produces a free plane which fails KM.

**Definition 1.1 (Rational denominator ring).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.denomRing`

*Formalization.* `D5/S3/Algebra/KernelMultiplicationLocalization.denomRing` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

D(a) is the subring of rational numbers whose reduced denominator divides a power of the natural number a. For positive a this is the integer ring with a inverted.

**Definition 1.2 (Mixed-prime module).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule`

*Formalization.* `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

The integer submodule M of the rational plane consists of (x,y) with x in D(10), y in D(15), and x−y in D(6).

**Theorem 1.3 (Scalar rigidity).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_scalar`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

Each integer-linear endomorphism acts on every vector of M by one rational scalar.

A rational number divisible in D(a) by every power of a prime coprime to a must vanish, because cross multiplication and coprimality force its reduced numerator to be divisible by arbitrarily large prime powers. All two-power divisions of (1,0), three-power divisions of (0,1), and five-power divisions of (1,1) belong to M. Linearity and these divisibilities force the matrix of images of the integer basis to be scalar. Clearing the denominators of any vector by a power of thirty extends this scalar formula to the whole module.

**Theorem 1.4 (The original module is KM).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_km`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_km` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

M satisfies Definition 2.1 over the integers.

Multiplication by a nonzero rational scalar is injective on the rational plane. A zero scalar yields the zero map. In each case the kernel is an ideal multiple of M.

**Theorem 1.5 (Unbounded denominators).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_not_finite`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_not_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

M is not finitely generated over the integers.

A finite generating set would admit one common power of thirty clearing its first coordinates. The same power would then clear every first coordinate by integer linearity. Arbitrary two-power divisions of the first basis vector contradict that uniform bound.

**Theorem 1.6 (The localized scalar ring).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.denomRing_thirty_localization`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationLocalization.denomRing_thirty_localization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

D(30) satisfies the Mathlib ring localization predicate at powers of the integer thirty.

Each power of thirty is invertible in D(30), every element clears to an integer by such a power, and the integer inclusion is injective.

**Definition 1.7 (Coordinate inclusion).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.localizationMap`

*Formalization.* `D5/S3/Algebra/KernelMultiplicationLocalization.localizationMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

The integer-linear map sends each coordinate of M to the same rational number in D(30).

**Theorem 1.8 (The localized module).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_isLocalized`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_isLocalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

The coordinate inclusion satisfies the Mathlib IsLocalizedModule predicate at powers of thirty.

The denominators act by bijective scalar multiplication. A common power of thirty sends any pair in D(30) squared into the integer lattice contained in M. The inclusion identifies no distinct elements.

**Theorem 1.9 (The projection obstruction).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.localized_not_km`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationLocalization.localized_not_km` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

The square of D(30) fails the KM condition over D(30).

For projection onto the first coordinate, every ideal element acting on (1,0) would have to vanish if the kernel were the corresponding ideal multiple. Thus that ideal is zero, but (0,1) is a nonzero member of the kernel.

**Theorem 1.10 (Failure of unconditional localization ascent).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationLocalization.km_localization_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationLocalization.km_localization_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

M is KM and is not finitely generated. Its localization at powers of thirty is free of rank two over D(30) and fails KM.

The scalar rigidity, denominator bound, localization predicates and projection obstruction establish all assertions. This resolves the failure of unconditional ascent in Section 11, Problem 1, and complements the torsion-free domain rank criterion.

## References

- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.denomRing`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.denomRing_thirty_localization`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.km_localization_counterexample`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.localizationMap`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.localized_not_km`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_isLocalized`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_km`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_not_finite`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationLocalization.mixedModule_scalar`
- Dependency: [D5/S3/Algebra/KernelMultiplicationRank](KernelMultiplicationRank.md)
