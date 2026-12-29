# Nonconstant incident component profiles exclude zero shared-phase rank

## Abstract

KramersPhaseRankZero

**Theorem 1.1 (Zero actual coefficient rows force a constant incident mass profile).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankZero.rank_zero_forces_constant_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankZero.rank_zero_forces_constant_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take four nonzero-entry complex arrays on the three incident rows, with unit total norm square for each component pair. If both coefficients of all four actual phaseRow rows vanish, the norm-square profile of at least one incident first component is constant. The shared-phase supplier determines the literal coefficients; the proof uses the four mixed bilinear identities and cyclic mass balance.

**Theorem 1.2 (Nonconstant full-support profiles have a nonzero actual row).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankZero.nonconstant_profile_nonzero_row`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankZero.nonconstant_profile_nonzero_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For both incident profiles nonconstant, the actual shared-phase equation system has at least one nonzero coefficient row. This is the algebraic core of the finite unit-phase fiber. The geometric frame gauge quotient, physical singleton and constant-row exclusion, and finite frame-class bound remain written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankZero.nonconstant_profile_nonzero_row`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankZero.rank_zero_forces_constant_profile`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation](KramersCommonPhaseAutocorrelation.md)
