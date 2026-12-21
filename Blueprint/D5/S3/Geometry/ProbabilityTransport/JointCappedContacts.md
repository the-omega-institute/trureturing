# Contact means under a nonnegative baseline

## Abstract

A baseline cap on negative contact densities characterizes nonnegative attainment.

**Theorem 1.1 (Attainment with a cap on removed density).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedContacts.exists_nonnegative_attainer_iff_capped_common_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedContacts.exists_nonnegative_attainer_iff_capped_common_mean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a measure on the real line, an almost-everywhere nonnegative baseline and an affine fit with absolute residual bounded by a positive tolerance almost everywhere. For a positive budget, the affine pairing bound is attained by a signed perturbation exactly when the positive and negative residual levels carry nonnegative unit densities with integrable time products and a common time mean, with half the budget times the negative contact density bounded by the baseline almost everywhere. The perturbation and its products with time and the readout are integrable. Both moments vanish, the absolute integral is at most the budget, and the perturbed baseline is nonnegative almost everywhere.

An attaining perturbation uses the full budget, with half of it in each sign. Nonnegativity limits the removed part pointwise. Conversely, scaling the difference of the contact densities by half the budget yields an attaining perturbation and preserves nonnegativity.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedContacts.exists_nonnegative_attainer_iff_capped_common_mean`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointContactMean](JointContactMean.md)
