# Weighted circuit parity and deletion loss

## Abstract

Rank-restricted antichain bounds for weighted circuit Walsh response and deletion loss.

**Theorem 1.1 (Fold two weighted signs into one bounded trapezoid).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.pairParity_trapezoid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.pairParity_trapezoid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Averaging the signed pair isolates an exact piecewise linear function with plateau at the smaller weight, declining to zero outside the summed-weight support.

**Theorem 1.2 (Control Walsh response and deletion loss by parity rank).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.weightedCubeParityDiscard`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.weightedCubeParityDiscard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The independent deletion loss is nonnegative, bounded by the signed-pair trapezoid, and their sum is bounded by the smaller weight. Among subsets of the chosen parity, positive support is an antichain, so the Lubell-Yamamoto-Meshalkin inequality uses only the largest binomial level of that parity. The displayed bound uses unnormalized finite sums.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.pairParity_trapezoid`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.weightedCubeParityDiscard`
