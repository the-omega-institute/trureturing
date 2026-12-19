# Three-threshold moment cancellation

## Abstract

Mixed moment cancellation at three distinct real thresholds.

**Theorem 1.1 (The four vanishing moments determine the paired shifts).**

Lean statement: `D5/S3/Analysis/ThreeThresholdMoments.cancels_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/ThreeThresholdMoments.cancels_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take three distinct real thresholds and two real coupling profiles. The differences in the profiles and their squares each have zero sum and zero threshold-weighted sum exactly when the profiles agree or have a common constant center and opposite nonzero shifts. Each shift is a multiple of the vector of signed cyclic threshold differences.

Write the profiles as the common center plus and minus a scale times that vector. For an affine combination of a constant, the threshold and the profile, the difference of the cubic sums divided by six is the oriented product of the three threshold differences times the linear term minus the cubic term in the scaled profile coefficient. The linear term also carries the square of the threshold coefficient.

The two moment constraints leave one dimension for each difference vector. Comparing the difference of squares with the first-power difference then fixes the common center. This classification supplies the algebra for the three-threshold construction that preserves the mixed moments. [Radiation moment subtraction experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3483)

## References

- Truth anchor: `D5/S3/Analysis/ThreeThresholdMoments.cancels_iff`
