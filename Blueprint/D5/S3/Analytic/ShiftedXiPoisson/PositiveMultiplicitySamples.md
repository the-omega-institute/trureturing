# The known multiplicity bound determines the rank behavior

## Abstract

Positive sampling of bounded Nyman multiplicities

**Theorem 1.1 (Identification at every design for one multiplicity or an even bound).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_identify_of_even_or_one`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_identify_of_even_or_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a known positive multiplicity bound M, rescaling the exact coefficient at a positive sample gives one square-root kernel column and the polynomial columns through degree M − 2. The kernel column is positive, which proves the single-weight case.

For an even bound, the derivative of the square-root kernel of order M − 1 is strictly negative in the interior. Repeated Rolle steps prevent a polynomial of degree at most M − 2 from matching this column at M points. Continuity at the right endpoint permits the sample at k = 1. The polynomial coordinates then recover all real weights.

**Theorem 1.2 (A collision at some design for an odd bound greater than one).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_collision_of_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_collision_of_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an odd bound of at least three, the derivative of order M − 1 is positive near depth zero and negative near depth one. Moving a strictly ordered tuple of interior depths continuously between those regions makes the leading interpolation coefficient cross zero.

The resulting polynomial gives a nonzero weight difference with zero readings. Its positive and negative parts give distinct nonnegative weights with the same exact readings. The total mass may vary.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_collision_of_odd`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_identify_of_even_or_one`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples](AnchoredMultiplicitySamples.md)
