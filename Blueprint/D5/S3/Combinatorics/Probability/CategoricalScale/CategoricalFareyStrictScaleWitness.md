# Strict integral realization of the exact-cap witness at a sufficiently large scale

## Abstract

CategoricalFareyStrictScaleWitness

The actual exact-cap rank-two quotient has both the stated integral primitive kernel and its corresponding real line. A strict real preimage of an integral target therefore admits a strict integral unit-box realization at a sufficiently large positive scale, by rounding the real kernel coefficient after scaling. This witness is useful for transporting the positive target to actual signed categorical carriers.

**Theorem 1.1 (Exact real kernel line).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness.fareyWitness_real_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness.fareyWitness_real_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal Bezout readout works over the reals as well: every real vector annihilated by the explicit quotient matrix is a real scalar multiple of its primitive integral circuit.

**Theorem 1.2 (Actual strictly positive integral scale).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness.fareyWitness_strict_integer_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness.fareyWitness_strict_integer_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An integral preimage is available by surjectivity. Translate along its real kernel line to the supplied strict preimage, choose a scale whose margins exceed the original coordinate bound, and round down the scaled kernel coordinate. This preserves the matrix image and leaves every integral coordinate strictly between zero and the scale.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness.fareyWitness_real_kernel`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness.fareyWitness_strict_integer_scale`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness](../CategoricalFareyExactCapWitness.md)
