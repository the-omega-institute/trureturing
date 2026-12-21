# Time means on the two contact levels

## Abstract

A shared time mean characterizes attainment of the two-moment affine bound.

**Theorem 1.1 (Attainment and matching probability densities).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointContactMean.exists_attainer_iff_common_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointContactMean.exists_attainer_iff_common_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a budget rho > 0 and an affine fit a + b w whose residual F(w) - (a + b w) has absolute value at most d almost everywhere, where d > 0. A signed density with integrable time and readout products, both moments zero and absolute-integral cost at most rho can attain the pairing rho times d exactly when the residual levels d and minus d carry nonnegative unit densities with the same finite first moment.

The positive and negative parts of an attaining density each use half the budget. Normalizing them preserves equality of their time means. Conversely, scaling the difference of two unit densities with the same mean by half the budget realizes both cancellations and reaches the affine bound.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointContactMean.exists_attainer_iff_common_mean`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointMomentAttainment](JointMomentAttainment.md)
