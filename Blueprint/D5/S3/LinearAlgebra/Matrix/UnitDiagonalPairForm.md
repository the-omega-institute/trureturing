# The form of two points with unit diagonal

## Abstract

For a symmetric rational function of pairs with value one on the diagonal, the form of two points is nonnegative at all weights exactly when the value of the pair lies between minus one and one.

K assigns an exact rational number to each pair of points. For rational weights s and t the two-point form is form(x, y, s, t) = s² K(x, x) + s t K(x, y) + t s K(y, x) + t² K(y, y). Rational numbers are finite ratios compared by value.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The upper bound from one pair of weights).**

$${(\forall x, y, \left(\left(\operatorname{K}\left(x, x\right) = 1 \land \operatorname{K}\left(y, y\right) = 1\right) \land \operatorname{K}\left(x, y\right) = \operatorname{K}\left(y, x\right)\right) \Rightarrow \left(\operatorname{K}\left(x, y\right) \le 1 \Leftrightarrow 0 \le \operatorname{form}\left(x, y, 1, -1\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/UnitDiagonalPairForm.reading_le_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With weights 1 and −1 the form is 2 − 2 K(x, y). No larger family of points and no larger matrix is needed.

This is Omega.FiniteRatio.kappa_le_one_iff.

**Theorem 1.2 (All two-point forms are nonnegative exactly between minus one and one).**

$${(\forall x, y, \left(\left(\operatorname{K}\left(x, x\right) = 1 \land \operatorname{K}\left(y, y\right) = 1\right) \land \operatorname{K}\left(x, y\right) = \operatorname{K}\left(y, x\right)\right) \Rightarrow \left({(\forall s, t, 0 \le \operatorname{form}\left(x, y, s, t\right))} \Leftrightarrow \left(-1 \le \operatorname{K}\left(x, y\right) \land \operatorname{K}\left(x, y\right) \le 1\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/UnitDiagonalPairForm.form_nonnegative_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two bounds come from the weights 1, 1 and 1, −1.

This is Omega.FiniteRatio.pairForm_nonneg_iff.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/UnitDiagonalPairForm.form_nonnegative_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/UnitDiagonalPairForm.reading_le_one_iff`
