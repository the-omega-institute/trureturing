# Remainders and squares under divisibility

## Abstract

One remainder determines another exactly by divisibility, and three times a nonzero square is no square.

All numbers are natural numbers. The remainder of t on division by m is written rem(t, m), and divides(d, m) says that m is a multiple of d. In the first theorem f ranges over functions from natural numbers to natural numbers. In the second A ranges over predicates of natural numbers.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (When one remainder determines another).**

$${(\forall m, d, \left(0 < m \land 0 < d\right) \Rightarrow \left({(\exists f, {(\forall t, \operatorname{f}\left(\operatorname{rem}\left(t, m\right)\right) = \operatorname{rem}\left(t, d\right))})} \Leftrightarrow \operatorname{divides}\left(d, m\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/DivisibilityObstructions.remainder_determined_iff_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If d divides m, the function f sends r to its remainder modulo d. Conversely, 0 and m have the same remainder modulo m, so they must have the same remainder modulo d.

This is Omega.Arithmetic.phaseDecoder_iff_dvd.

**Theorem 1.2 (When one remainder tells whether another vanishes).**

$${(\forall m, d, \left(0 < m \land 0 < d\right) \Rightarrow \left({(\exists A, {(\forall t, \operatorname{A}\left(\operatorname{rem}\left(t, m\right)\right) \Leftrightarrow \operatorname{rem}\left(t, d\right) = 0)})} \Leftrightarrow \operatorname{divides}\left(d, m\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/DivisibilityObstructions.zero_remainder_testable_iff_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Testing only whether the remainder modulo d is zero already requires d to divide m.

This is Omega.Arithmetic.phaseResetTest_iff_dvd.

**Theorem 1.3 (Three times a nonzero square is not a square).**

$${(\forall a, b, b \ne 0 \Rightarrow a \cdot a \ne 3 \cdot b \cdot b)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/DivisibilityObstructions.square_ne_three_mul_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The case a = b = 0 is excluded by the hypothesis on b. With denominators cleared, the statement says that no quotient a/b has square 3.

This is Omega.Arithmetic.no_square_eq_three_mul_square.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/DivisibilityObstructions.remainder_determined_iff_dvd`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/DivisibilityObstructions.square_ne_three_mul_square`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/DivisibilityObstructions.zero_remainder_testable_iff_dvd`
