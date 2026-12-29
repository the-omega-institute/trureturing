# Sign criteria for a quadratic form in two variables

## Abstract

Exact criteria for a rational quadratic form in two variables to be nonnegative or positive, by the Schur complement and by the coefficients.

The coefficients a, b, c and the variables x, y are rational numbers, given as exact finite ratios and ordered by value. The Schur complement of c is a − b²/c.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (When the form is nonnegative).**

$${(\forall a, b, c, {(\forall x, y, 0 \le a \cdot x^{2} + 2 \cdot b \cdot x \cdot y + c \cdot y^{2})} \Leftrightarrow \left(\left(0 < c \land 0 \le a - \frac{b^{2}}{c}\right) \lor \left(\left(c = 0 \land b = 0\right) \land 0 \le a\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ScalarSchurCriterion.form_nonnegative_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For c = 0 the convention b²/0 = 0 would lose the condition b = 0, so this case is stated separately.

This is Omega.LagrangeSchur.scalarForm_nonneg_iff.

**Theorem 1.2 (When the form is positive).**

$${(\forall a, b, c, {(\forall x, y, \left(\neg {(x = 0 \land y = 0)}\right) \Rightarrow 0 < a \cdot x^{2} + 2 \cdot b \cdot x \cdot y + c \cdot y^{2})} \Leftrightarrow \left(0 < c \land 0 < a - \frac{b^{2}}{c}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ScalarSchurCriterion.form_positive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.LagrangeSchur.scalarForm_pos_iff.

**Theorem 1.3 (The criterion without division).**

$${(\forall a, b, c, {(\forall x, y, 0 \le a \cdot x^{2} + 2 \cdot b \cdot x \cdot y + c \cdot y^{2})} \Leftrightarrow \left(\left(0 \le a \land 0 \le c\right) \land b^{2} \le a \cdot c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ScalarSchurCriterion.form_nonnegative_iff_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two diagonal coefficients and the determinant are nonnegative. This one condition covers both cases of the first theorem.

This is Omega.LagrangeSchur.scalarForm_nonneg_iff_coefficients.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ScalarSchurCriterion.form_nonnegative_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ScalarSchurCriterion.form_nonnegative_iff_coefficients`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ScalarSchurCriterion.form_positive_iff`
