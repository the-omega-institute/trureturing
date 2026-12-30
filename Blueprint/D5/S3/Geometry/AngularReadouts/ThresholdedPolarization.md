# Thresholded coordinate and signed-pair recovery

## Abstract

A sharp threshold for real unit-vector recovery from clipped coordinate and signed-pair intensities.

**Theorem 1.1 (Sharp threshold for recovery up to sign).**

Lean statement: `D5/S3/Geometry/AngularReadouts/ThresholdedPolarization.sharp_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ThresholdedPolarization.sharp_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real unit vector with n at least two coordinates, read each coordinate square and the squares of each pairwise sum and difference divided by two. Each labeled reading retains the positive part after subtracting a common real threshold. These readings determine the vector up to an overall sign exactly when twice the threshold times the number of other coordinates is at most one.

Use a coordinate of largest absolute value as an anchor. A positive axis reading determines its magnitude. If all axis readings vanish under the bound, the unit norm determines that every coordinate square equals the threshold. Fix the anchor to be positive. For any other nonzero coordinate, the larger signed-pair intensity lies strictly above threshold, even at equality in the bound. Its label determines the relative sign and its retained value gives the magnitude. The same comparison rules out equality of two readouts when only one of the corresponding coordinates is zero.

Above the bound, take two vectors with n minus one equal positive coordinates and one sufficiently small coordinate of opposite signs, scaled to unit norm. Both pair readings involving the small coordinate vanish, while all axes and the remaining pairs agree. The vectors differ even up to an overall sign.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/ThresholdedPolarization.sharp_threshold`
