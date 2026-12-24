# Differences of densities with common bounds

## Abstract

Which signed profiles are differences of two bounded probability densities.

**Theorem 1.1 (Joint normalization in a common density interval).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/BoundedDensityDifference.exists_bounded_density_difference_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/BoundedDensityDifference.exists_bounded_density_difference_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P be a probability measure, h measurable, and lo and upp real. Two measurable functions in [lo, upp] almost everywhere can each integrate to one and differ by h exactly when h has mean zero, |h| ≤ upp − lo almost everywhere, and ∫ max(h, 0) dP ≤ min(1 − lo, upp − 1). The bounds imply integrability. For lo ≥ 0 the functions are probability densities.

The positive part of h fits below each of the excesses p − lo and upp − q. Conversely write m for its integral. Zero total difference gives equal positive and negative masses. The common part can vary pointwise between lo and upp − |h|. A constant fraction of the available interval provides exactly the integrated mass 1 − m. When the interval has zero integrated width, the two mass inequalities force the required additional mass to zero.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/BoundedDensityDifference.exists_bounded_density_difference_iff`
