# Exact closed-box universal spectrum at every determinant cap

## Abstract

CategoricalClosedBoxUniversal

Every positive universal scale for closed intrinsic boxes is a common multiple of all positive denominators through the determinant cap. The actual boundary period-conductor theorem and exact-cap period witnesses supply both directions. The least common multiple formulation is literal.

**Theorem 1.1 (Exact least common multiple test).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_divisor_iff_lcm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_divisor_iff_lcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Divisibility by every positive integer at most the determinant cap is equivalent to divisibility by their finite least common multiple.

**Theorem 1.2 (Normalized period conductor bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.divisible_scale_normalized_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.divisible_scale_normalized_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a boundary period d, the common multiple scale divided by d is divisible by every denominator up to the quotient cap. Consecutive maximal denominators are coprime and their product bounds the normalized conductor; the unit quotient is immediate.

**Theorem 1.3 (Every common multiple is sufficient).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_of_divisors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_of_divisors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual original closed-box period conductor produces a scaled integral table using the normalized scale bound.

**Theorem 1.4 (Every denominator is necessary).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_divisors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_divisors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive denominator at most the given cap, the actual exact-cap boundary matrix exposes a feasible closed box whose integer scales require that denominator.

**Theorem 1.5 (Exact universal closed-box scale spectrum).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_divisor_spectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_divisor_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Universal capped integral liftability from closed real feasibility holds exactly for common multiples of the positive denominators through the cap.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.divisible_scale_normalized_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_divisor_spectrum`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_divisors`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_closed_box_of_divisors`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedBoxUniversal.universal_divisor_iff_lcm`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement](../CategoricalBoundaryComplement.md)
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor](../CategoricalBoundarySharpConductor.md)
