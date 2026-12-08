# Fixed-error elimination in the double-swap chart

## Abstract

Fixed-error elimination in the double-swap chart

**Theorem 1.1 (The exact signal fixes the sum and product readouts).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.candidate_of_original_readouts`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.candidate_of_original_readouts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reflected squared difference fixes the product of the two within-pair deficits. The observed center-gap signal fixes their sum as a quadratic in the product of the two inverse intensities.

**Theorem 1.2 (An exact negative discriminant witness rules out a zero polynomial).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.quartic_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.quartic_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two affine cross deficits have strictly ordered zero crossings. Between them, sufficiently close to the earlier root, the forced discriminant is negative. Therefore the fixed-error elimination polynomial is nonzero without a generic resultant hypothesis.

**Theorem 1.3 (Four is an upper bound on the positive ordered intensity pairs).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.four_intensity_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.four_intensity_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unequal within-pair overlaps determine the ordered deficits at each root of the exact degree-at-most-four polynomial. The positive ordered intensity pair is then unique. This is a necessary filter and not an existence result or a stationarity exclusion; the equal-overlap case is not covered.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.candidate_of_original_readouts`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.four_intensity_pairs`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.quartic_ne_zero`
