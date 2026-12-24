# Opposite-pair null probes for physical latitude

## Abstract

Opposite-pair null probes for physical latitude

**Theorem 1.1 (The two opposite source probes have exact calibrated expectations).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.opposite_probe_evaluations`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.opposite_probe_evaluations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unit-site spinors make both diagonal parts explicit. The opposite source overlap is precisely the imbalance, not a proxy matrix.

**Theorem 1.2 (The smaller opposite overlap bounds any improvement below half).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.opposite_pair_deficit_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.opposite_pair_deficit_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both opposite real overlaps must be positive for a strict feasible improvement.

**Theorem 1.3 (One controlled opposite overlap gives a cubic deficit bound).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.cubic_deficit_of_one_opposite`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.cubic_deficit_of_one_opposite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A bound on just one opposite overlap suffices; the other coordinates remain free. This does not by itself imply localization or optimality.

**Theorem 1.4 (The probe jet is the exact linear coefficient of the physical calibrated matrix).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.calibrated_physical_jet_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.calibrated_physical_jet_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The variation uses the two original balanced spinor factors and the literal latitude source. All remaining calibrated matrix terms carry at least two powers of the imbalance.

**Theorem 1.5 (Both probe families are null for calibrated slack at balance).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.balanced_calibrated_probes_are_null`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.balanced_calibrated_probes_are_null` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation in the exact rank-one balanced slack vanishes for every real probe amplitude.

**Theorem 1.6 (Positive first-order null compression forces opposite overlap derivatives to cancel).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.balanced_opposite_jet_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.balanced_opposite_jet_cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two physical null families each give an affine expression in the real probe amplitude, so its slope must vanish. These two linear constraints force cancellation of the opposite real overlap jets.

**Theorem 1.7 (Cancelled opposite jets give a quartic deficit bound).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.quartic_deficit_of_cancelled_opposites`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.quartic_deficit_of_cancelled_opposites` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With second-order overlap bounds, the exact opposite test precludes more than a quartic improvement below one half. Localization of arbitrary optimizing companions remains separate.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.balanced_calibrated_probes_are_null`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.balanced_opposite_jet_cancellation`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.calibrated_physical_jet_exact`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.cubic_deficit_of_one_opposite`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.opposite_pair_deficit_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.opposite_probe_evaluations`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.quartic_deficit_of_cancelled_opposites`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic](PhysicalLatitudeRankTwoCubic.md)
