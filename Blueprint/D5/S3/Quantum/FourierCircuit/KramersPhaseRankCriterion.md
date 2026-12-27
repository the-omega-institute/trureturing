# Actual phase matrix rank criteria and cyclic uniqueness

## Abstract

KramersPhaseRankCriterion

**Theorem 1.1 (Actual constant mean residual sum).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_mean_constant_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_mean_constant_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two constant Laurent mean gate residuals sum to eight times the product of actual incident handedness coordinates.

**Theorem 1.2 (Strict actual mean folded coefficients not both zero).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_mean_folded_not_both_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_mean_folded_not_both_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both actual mean gates and nonzero incident handedness prohibit both mean affine coefficients from vanishing, excluding strict rank-zero feasibility.

**Theorem 1.3 (Affine gate sum over a zero-sum phase triple).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.triple_affine_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.triple_affine_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of three evaluated affine gates at a zero-sum phase triple is exactly three times the constant coefficient.

**Theorem 1.4 (Third unit cubic root).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.third_unit_cubic_root`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.third_unit_cubic_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct first and second roots of the same unit cubic force the third unit root by the zero-sum relation.

**Theorem 1.5 (Mean gate sum lower bound at any unit phase).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.mean_gate_sum_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.mean_gate_sum_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two actual shape mean norm residuals sum to at least minus twelve, independent of their vanishing.

**Theorem 1.6 (Two mean-compatible phases force handedness separation).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.two_mean_phases_handedness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.two_mean_phases_handedness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two distinct unit physical cubic phases satisfy both mean gates, actual handedness product is at least minus one half. This provides the continuous uniqueness restriction in Corollary 9.1 of the source.

**Theorem 1.7 (Phase-free rank-one line cubic criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_line_cubic_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_line_cubic_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact iff polynomial test for a real affine line to contain a unit cubic root, including tangent and zero imaginary coefficient cases.

**Theorem 1.8 (Phase-free independent affine pair cubic criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_pair_cubic_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_pair_cubic_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact iff Cramer polynomial test for two independent real affine rows and the unit cubic.

**Theorem 1.9 (Complete rank-two affine system cubic criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_system_rank_two_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_system_rank_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The independent pivot determines one candidate and all other rows are checked by explicit augmented consistency equalities.

**Theorem 1.10 (Complete rank-one affine system cubic criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_system_rank_one_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_system_rank_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under rank-one coefficient span, augmented consistency and the scalar phase-free cubic criterion are necessary and sufficient.

**Theorem 1.11 (Indexed actual affine row expansion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.indexed_affine_row`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.indexed_affine_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal five row list has explicit real constant, real coefficient, and imaginary coefficient columns.

**Theorem 1.12 (Actual indexed five-row matrix equivalence).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_indexed_affine_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_indexed_affine_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both full relative physical Fourier flatPair gates are exactly equivalent to the actual five-by-three affine matrix evaluated at the literal relative phase.

**Theorem 1.13 (Actual shape rank-two phase-free criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_shape_rank_two_phase_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_shape_rank_two_phase_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a fixed actual shape, existence of a unit cubic phase satisfying all five affine rows is equivalent to the exact rank-two polynomial test. This proves the phase-test component of Theorem 8.1, not native reconstruction of new Incident rows.

**Theorem 1.14 (Actual shape rank-one phase-free criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_shape_rank_one_phase_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_shape_rank_one_phase_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a fixed actual shape of rank one, existence of a unit cubic phase satisfying all five affine rows is equivalent to augmented consistency and the rank-one polynomial test. Native row reconstruction for a newly chosen phase is outside this module; no unrestricted MUB6 claim.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_indexed_affine_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_mean_constant_sum`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_mean_folded_not_both_zero`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_shape_rank_one_phase_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.actual_shape_rank_two_phase_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_line_cubic_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_pair_cubic_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_system_rank_one_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.affine_system_rank_two_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.indexed_affine_row`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.mean_gate_sum_lower`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.third_unit_cubic_root`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.triple_affine_sum`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseRankCriterion.two_mean_phases_handedness`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersFullRelativeModes](KramersFullRelativeModes.md)
