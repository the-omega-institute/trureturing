# Equality and near-optimality at a compact cutoff

## Abstract

The difference between a cutoff certificate and a feasible corrected payoff decomposes into four losses on the actual measures.

**Theorem 1.1 (Exact loss at a cutoff).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_loss_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_loss_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a continuous readout on a compact carrier, take a feasible pair and split the cap into the removal and its unused remainder. The certificate gap equals the added-measure deficit, the cutoff times the unused budget, the removal shortfall below the cutoff, and the unused-capacity surplus above the cutoff. The identity holds for every real cutoff.

**Theorem 1.2 (All equality cases).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_eq_cutoff_cost_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_eq_cutoff_cost_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the deficit relative to a maximizing corrected readout and use a nonnegative cutoff. Equality puts the addition on the maximum and fills the common budget at a positive cutoff. Removal below the cutoff and unused capacity above it have zero mass. Each part may have mass at the cutoff.

**Theorem 1.3 (Combined mass of violations).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_violation_mass_le`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_violation_mass_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive threshold for the size of a violation. Add the mass of the addition whose deficit reaches that threshold, the removal that far below the cutoff, and the unused cap that far above it. Their sum is at most the certificate gap divided by the threshold.

**Theorem 1.4 (Any minimizing cutoff gives the attained value).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_value_eq_cutoff_cost`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_value_eq_cutoff_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonnegative minimizer of the scalar certificate at a maximizing corrected readout gives the original greatest feasible corrected payoff. The scalar objective is identical at any two maximizing readouts.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_eq_cutoff_cost_iff`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_loss_identity`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_value_eq_cutoff_cost`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss.fixed_slope_violation_mass_le`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff](JointCappedMeasureCutoff.md)
