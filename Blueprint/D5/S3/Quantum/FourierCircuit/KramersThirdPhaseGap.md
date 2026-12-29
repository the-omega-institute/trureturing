# Actual third-phase separation and simultaneous-flip exclusion

## Abstract

KramersThirdPhaseGap

**Theorem 1.1 (same flip third).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.same_flip_third`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.same_flip_third` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the scalar ellipse frame the repeated and flipped axis case forces a third-phase gate absolute residual strictly above 39/16.

**Theorem 1.2 (both flip critical).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.both_flip_critical`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.both_flip_critical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The simultaneous flipped-coordinate relaxation forces both squared axes to 16, both real intercept coordinates squared to 2, zero complementary offsets and residuals exactly 12.

**Theorem 1.3 (third gap).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.third_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.third_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every pair of compatible distinct scalar frame evaluations under the stated equations forces the third gate residual strictly above 39/16.

**Theorem 1.4 (actual third phase gap).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.actual_third_phase_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.actual_third_phase_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two distinct unit phases with common cube and both actual mean gates vanishing, the third cubic phase has at least one mean gate absolute residual greater than 39/16.

**Theorem 1.5 (critical axes no rawM two).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.critical_axes_no_rawM_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.critical_axes_no_rawM_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual incident data with both critical axes equal to 16 cannot have squared real raw intercept equal to two.

**Theorem 1.6 (actual distinct phase axis repeat).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.actual_distinct_phase_axis_repeat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.actual_distinct_phase_axis_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two distinct unit phases with common cube and both actual mean gates vanishing must have equal horizontal or equal vertical ellipse projection, excluding simultaneous flip also at critical covariance.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.actual_distinct_phase_axis_repeat`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.actual_third_phase_gap`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.both_flip_critical`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.critical_axes_no_rawM_two`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.same_flip_third`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersThirdPhaseGap.third_gap`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersTwoPhaseGap](KramersTwoPhaseGap.md)
