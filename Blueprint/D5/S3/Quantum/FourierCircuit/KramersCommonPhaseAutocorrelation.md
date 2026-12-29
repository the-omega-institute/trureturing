# Shared quaternionic relative phase and cyclic autocorrelation

## Abstract

KramersCommonPhaseAutocorrelation

**Definition 1.1 (Directed three-cycle cross-correlation).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.cross`

*Formalization.* `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.cross` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The three explicitly indexed cyclic successor products define the directed cross-correlation.

**Definition 1.2 (Shared relative phase).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.commonPhase`

*Formalization.* `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.commonPhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four component phases combine into the single product A B conjugate(C D).

**Definition 1.3 (Affine mixed row).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.mix`

*Formalization.* `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.mix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Pointwise mixture of two complex arrays with one common scalar phase.

**Theorem 1.4 (Shared phase is unit).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.commonPhase_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.commonPhase_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unit input scalar phases give a unit relative phase.

**Theorem 1.5 (First quaternion component factor).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.first_component_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.first_component_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact expansion separates the overall scalar and the common relative phase.

**Theorem 1.6 (Second quaternion component factor).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.second_component_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.second_component_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second component uses the same relative phase with the opposite sign.

**Theorem 1.7 (Unit scalar invariance).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.cross_scale_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.cross_scale_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common unit factor leaves the cyclic directed cross-correlation unchanged.

**Theorem 1.8 (Autocorrelation affine in the unit phase).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.mix_autocorrelation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.mix_autocorrelation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quadratic self term reduces to a constant, leaving one phase term and its conjugate.

**Theorem 1.9 (Four real common phase constraints).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.two_autocorrelations_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.two_autocorrelations_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both cyclic autocorrelations vanish exactly when the four real affine equations hold at the same unit phase.

**Definition 1.10 (Literal first relative row).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.firstRelative`

*Formalization.* `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.firstRelative` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first component of the pointwise relative quaternion expression records all four phase factors.

**Definition 1.11 (Literal second relative row).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.secondRelative`

*Formalization.* `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.secondRelative` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The second component of the pointwise relative quaternion expression records the relative minus sign.

**Theorem 1.12 (First relative autocorrelation reduction).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.first_relative_autocorrelation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.first_relative_autocorrelation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal first row autocorrelation equals that of the shared phase mixture.

**Theorem 1.13 (Second relative autocorrelation reduction).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.second_relative_autocorrelation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.second_relative_autocorrelation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal second row autocorrelation equals that of the same shared phase mixture.

**Theorem 1.14 (Exactly one shared unit phase suffices).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.shared_phase_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.shared_phase_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Existence of four independent unit input phases with both literal autocorrelations zero is equivalent to existence of a single shared unit phase. This is the finite algebraic interface; the generic profile exclusion remains written mathematics.

**Definition 1.15 (Actual four coefficient rows).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.phaseRow`

*Formalization.* `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.phaseRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two Boolean indices select relative component and real or imaginary part; each triple records two coefficients and the right-hand side.

**Theorem 1.16 (Literal compatibility iff four real equations on the circle).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.shared_phase_real_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.shared_phase_real_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four original unit component phases are existentially compatible exactly when one point on the real unit circle satisfies all four actual rows.

**Definition 1.17 (Augmented minor of three actual rows).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.phaseMinor`

*Formalization.* `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.phaseMinor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicit three by three determinant uses the actual coefficient and right-hand-side columns, with no rank assumption.

**Theorem 1.18 (Nonzero actual minor excludes all component phases).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.nonzero_phase_minor_incompatible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.nonzero_phase_minor_incompatible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any nonzero augmented minor of the four actual equations precludes a compatible quadruple of component phases. This is the finite certificate operation, not a formalization of the generic analytic theorem or its branch enumeration.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.commonPhase`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.commonPhase_unit`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.cross`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.cross_scale_unit`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.firstRelative`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.first_component_factor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.first_relative_autocorrelation`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.mix`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.mix_autocorrelation`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.nonzero_phase_minor_incompatible`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.phaseMinor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.phaseRow`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.secondRelative`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.second_component_factor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.second_relative_autocorrelation`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.shared_phase_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.shared_phase_real_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation.two_autocorrelations_iff`
