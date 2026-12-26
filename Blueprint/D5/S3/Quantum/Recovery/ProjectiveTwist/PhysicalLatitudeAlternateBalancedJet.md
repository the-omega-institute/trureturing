# First-jet obstruction at another balanced latitude phase

## Abstract

First-jet obstruction at another balanced latitude phase

**Theorem 1.1 (The alternate balanced Gram is a unit-site two-factor companion).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_unit_sites`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_unit_sites` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalization uses the exact square root of two on the two literal spinors.

**Theorem 1.2 (The alternate admissible phase has rank-one calibrated slack).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_rank_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_rank_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original latitude calibration at balance and one half agrees entrywise with an explicit positive outer product.

**Theorem 1.3 (A zero calibrated first jet permits two favorable opposite real derivatives).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_first_order_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_first_order_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both opposite derivatives are exactly two, every unit-site first derivative vanishes, and the entire calibrated first jet is zero. This precludes extending the other balanced chart's first-order cancellation to all balanced phases; higher-order feasibility is not claimed.

**Theorem 1.4 (Two nonconstant Fourier probes give exact competing signs).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.two_mode_evaluations`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.two_mode_evaluations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recovery threshold drops out of both tests because the two probes have zero coordinate sum. No asymptotic truncation is used.

**Theorem 1.5 (The full alternate two-mode circulant branch is infeasible away from balance).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_circulant_branch_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_circulant_branch_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every nonzero physical imbalance the two exact Fourier tests require opposite signs for the weight adjustment. This rules out the entire two-mode circulant correction, not general noncirculant companions.

**Theorem 1.6 (Every normalized second correction to the explicit alternate jet fails a Fourier test).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.noncirculant_second_jet_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.noncirculant_second_jet_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Arbitrary second spinor increments are permitted, including noncirculant ones. The sum of the two calibrated second coefficients is minus twenty-four.

**Theorem 1.7 (The split family has a uniform negative second pressure).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.split_family_pressure_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.split_family_pressure_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the explicit physical split family, opposite real slopes two plus or minus the splitting parameter constrain the second Fourier pressure to at most minus eight; arbitrary normalized second corrections are allowed.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_first_order_counterexample`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_rank_one`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_unit_sites`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_circulant_branch_impossible`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.noncirculant_second_jet_obstruction`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.split_family_pressure_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.two_mode_evaluations`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic](PhysicalLatitudeRankTwoCubic.md)
