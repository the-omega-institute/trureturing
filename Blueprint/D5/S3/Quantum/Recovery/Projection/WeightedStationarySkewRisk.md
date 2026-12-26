# Actual nonreversible shared-row recovery gate

## Abstract

Weighted stationary skew recovery

**Theorem 1.1 (Exact shared-row probability gate from weighted centered moments).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk.actual_weighted_perturbation_row`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk.actual_weighted_perturbation_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a weighted positive perturbation with a lower matrix-entry floor, exact linear first moment and dominated quadratic second moment imply an exact reciprocal inequality. Normalizing the original source probability by the stationary weights and applying finite Cauchy-Schwarz gives the actual full rowProbability gate for arbitrary source and destination probabilities.

**Theorem 1.2 (Literal three-label skew circulation satisfies all shared-row tests).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk.actual_three_label_nonreversible_row`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk.actual_three_label_nonreversible_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the displayed exact rational stationary-weight and risk boxes, the concrete three-label skew circulation gives entrywise nonnegative physical shared routes, exact residual shared column sums and all full probability row tests. The finite cubic/skew weighted moment identities discharge the general perturbation certificate. The secular root, private singleton completion, all-CPTP optimum and obstruction to every diagonally symmetrizable optimal route remain separate written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk.actual_three_label_nonreversible_row`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk.actual_weighted_perturbation_row`
- Dependency: [D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk](DoublyStochasticDirectedRisk.md)
