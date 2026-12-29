# Canonical twirled-Petz channel and QEC threshold equality

## Abstract

The canonical twirled-Petz channel satisfies the four-thirds infidelity bound and has the exact same recoverable region and threshold as ordinary Petz recovery.

**Definition 1.1 (Support-completed rotated Petz map).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.rotatedPetzAction`

*Formalization.* `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.rotatedPetzAction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matrix action of the support-completed rotated Petz recovery channel at rotation parameter t, combining the rotated Petz Kraus sum with the reference reset on the output kernel.

**Definition 1.2 (Fixed-rotation squared entanglement fidelity).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.rotatedFidelity`

*Formalization.* `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.rotatedFidelity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The double sum of squared moduli of traces giving the canonical squared entanglement fidelity f_t of the support-completed rotated Petz decoder at rotation parameter t.

**Definition 1.3 (Canonical twirled-Petz squared entanglement fidelity).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.twirledFidelity`

*Formalization.* `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.twirledFidelity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Lebesgue integral of beta0(t) f_t over the real line, where beta0(t) = pi / (2 (cosh(pi t) + 1)).

**Theorem 1.4 (Existence, exact fidelity, and four-thirds comparison of the canonical twirled-Petz quantum channel).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.exists_canonicalTwirledPetzChannel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.exists_canonicalTwirledPetzChannel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integrating the entries of the support-completed rotated Petz map against beta0(t) defines a genuine finite-dimensional completely positive trace-preserving quantum channel. Complete positivity follows from integrating the amplified positive semidefinite quadratic forms pointwise; trace preservation follows from unit normalization of beta0; linearity of canonical entanglement fidelity yields fidelity(R, twirled comp noise) = twirledFidelity K sigma; and combining this identity with the ordinary completed Petz bridge yields 1 - F(petz comp noise) <= 1 - F(twirled comp noise) <= (4 / 3) (1 - F(petz comp noise)) for every completed ordinary Petz channel.

**Theorem 1.5 (Ordinary completed Petz fidelity equals rotatedFidelity at zero).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.ordinaryPetz_fidelity_eq_rotatedFidelity_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.ordinaryPetz_fidelity_eq_rotatedFidelity_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any recovery channel acting by the ordinary Petz Kraus family sqrt(R) K_a* W_tau plus the output-kernel reference reset has canonical squared entanglement fidelity equal to rotatedFidelity K sigma 0.

**Theorem 1.6 (Two-sided canonical twirled-Petz infidelity bounds).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.canonical_twirledPetz_infidelity_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.canonical_twirledPetz_infidelity_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite-dimensional density state sigma and trace-preserving Kraus family K, 1 - f_0 <= 1 - f_tw <= (4 / 3) (1 - f_0), uniformly in all dimensions. The lower bound integrates f_t <= f_0 against beta0, and the upper bound integrates 1 - f_t <= (1 + t^2) (1 - f_0) using integral beta0 = 1 and integral t^2 beta0(t) dt = 1 / 3.

**Theorem 1.7 (Filter-general recovery equivalence between twirled, rotated, and ordinary Petz).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.kim_twirled_petz_threshold_equivalence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.kim_twirled_petz_threshold_equivalence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any family of finite-dimensional states and trace-preserving Kraus noise channels indexed along any filter, canonical twirled-Petz squared entanglement fidelity converges to one if and only if ordinary Petz squared entanglement fidelity converges to one, and the same equivalence holds for every fixed rotation parameter t.

**Theorem 1.8 (Equality of recoverable regions and thresholds).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.kim_recoverable_region_and_threshold_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.kim_recoverable_region_and_threshold_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real-parameterized code and noise family, the set of parameters at which canonical twirled-Petz entanglement fidelity tends to one equals the corresponding set for ordinary Petz recovery, and likewise for every fixed rotation parameter t. Consequently, their threshold suprema coincide identically.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.canonical_twirledPetz_infidelity_bounds`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.exists_canonicalTwirledPetzChannel`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.kim_recoverable_region_and_threshold_eq`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.kim_twirled_petz_threshold_equivalence`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.ordinaryPetz_fidelity_eq_rotatedFidelity_zero`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.rotatedFidelity`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.rotatedPetzAction`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.twirledFidelity`
- Dependency: [D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments](CanonicalWeightMoments.md)
- Dependency: [D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection](RotatedPetzProjection.md)
