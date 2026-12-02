# The known multiplicity bound determines the rank behavior

## Abstract

Positive sampling of bounded Nyman multiplicities

**Theorem 1.1 (Rank criterion at distinct positive nodes).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_injective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a known bound M of at least two and M distinct sample locations in (0, 1], with depth r = 4k/(1 + k)². After rescaling each exact reading by (1 + k)r², an invertible change of the weight coordinates gives the column H(r) = (1 + √(1 − r))²/r² and the polynomial columns of degrees zero through M − 2.

The samples identify all real weights exactly when the coefficient of degree M − 1 in the Lagrange interpolant of H is nonzero. If the coefficient vanishes, that interpolant gives a polynomial dependence and a nonzero signed weight vector with zero readings. Splitting the vector into positive and negative parts gives a collision between nonnegative weights with unrestricted total mass.

**Theorem 1.2 (Identification at every design for one multiplicity or an even bound).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_identify_of_even_or_one`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_identify_of_even_or_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a known bound M, take M distinct locations in (0, 1]. At M = 1 the sole rescaled sample is a positive multiple of the single weight.

For an even bound, the derivative of the square-root kernel of order M − 1 is strictly negative in the interior. Repeated Rolle steps identify the highest interpolation coefficient with an interior derivative value divided by a positive factorial. Continuity at the right endpoint permits the sample at k = 1.

**Theorem 1.3 (A collision at some design for an odd bound greater than one).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_collision_of_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_collision_of_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an odd bound of at least three, the derivative of order M − 1 is positive near depth zero and negative near depth one. Moving a strictly ordered tuple of interior depths continuously between those regions makes the leading interpolation coefficient cross zero.

The resulting polynomial gives a nonzero weight difference with zero readings. Its positive and negative parts give distinct nonnegative weights with the same exact readings. The total mass may vary.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_collision_of_odd`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_identify_of_even_or_one`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples.positive_samples_injective_iff`
- Dependency: [D5/S3/Analytic/Interpolation/UniformCoefficientBudget](../Interpolation/UniformCoefficientBudget.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples](AnchoredMultiplicitySamples.md)
