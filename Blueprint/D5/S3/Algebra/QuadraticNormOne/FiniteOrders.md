# Elements of finite order in a quadratic algebra

## Abstract

The elements of finite order in a quadratic algebra have order 1, 2, 3, 4 or 6, which is read off from trace and norm, the discriminant decides which orders occur, and over the rational numbers the elements of finite order in two such algebras are listed.

The elements of the algebra are z = x + yt with t² = bt + c. The trace tr(z) is 2x + by, the norm N(z) is x² + bxy − cy² and the discriminant δ, written delta, is b² + 4c. The word finite(z) means that some positive power of z is one, and ord(z) is the least positive exponent with this property.

The integers are assumed to be integrally closed in the coefficients. This means that only the integer zero becomes zero there, and that every root of a monic polynomial with integer coefficients is an integer.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Orders from trace and norm).**

$${(\forall z, \left(\left(\left(\left(\operatorname{ord}\left(z\right) = 2 \Leftrightarrow \left(z = -1 \lor \left(\operatorname{N}\left(z\right) = -1 \land \operatorname{tr}\left(z\right) = 0\right)\right)\right) \land \left(\operatorname{ord}\left(z\right) = 3 \Leftrightarrow \left(\operatorname{N}\left(z\right) = 1 \land \operatorname{tr}\left(z\right) = -1\right)\right)\right) \land \left(\operatorname{ord}\left(z\right) = 4 \Leftrightarrow \left(\operatorname{N}\left(z\right) = 1 \land \operatorname{tr}\left(z\right) = 0\right)\right)\right) \land \left(\operatorname{ord}\left(z\right) = 6 \Leftrightarrow \left(\operatorname{N}\left(z\right) = 1 \land \operatorname{tr}\left(z\right) = 1\right)\right)\right) \land \left(\operatorname{finite}\left(z\right) \Rightarrow \left(\left(\left(\left(\operatorname{ord}\left(z\right) = 1 \lor \operatorname{ord}\left(z\right) = 2\right) \lor \operatorname{ord}\left(z\right) = 3\right) \lor \operatorname{ord}\left(z\right) = 4\right) \lor \operatorname{ord}\left(z\right) = 6\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.order_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients lie in a commutative ring in which a nonzero integer multiple of an element is zero only for the element zero. The ring need not be a field.

The clauses come from Omega.QuadPoly.orderOf_classification.

**Theorem 1.2 (Which orders occur).**

$$\left(\left(\left({(\exists z, \operatorname{ord}\left(z\right) = 4)} \Leftrightarrow {(\exists s, s \ne 0 \land s^{2} = -delta)}\right) \land \left({(\exists z, \operatorname{ord}\left(z\right) = 3)} \Leftrightarrow {(\exists s, s \ne 0 \land s^{2} = -\left(3 \cdot delta\right))}\right)\right) \land \left({(\exists z, \operatorname{ord}\left(z\right) = 6)} \Leftrightarrow {(\exists s, s \ne 0 \land s^{2} = -\left(3 \cdot delta\right))}\right)\right) \land \left({(\exists z, \operatorname{ord}\left(z\right) = 2 \land z \ne -1)} \Leftrightarrow {(\exists s, s \ne 0 \land s^{2} = delta)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.order_exists_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients lie in a field, and s runs through its elements.

This is Omega.QuadPoly.exists_orderOf_iff.

**Theorem 1.3 (The elements of finite order when −δ is a square).**

$${(\forall s, z, \left(s \ne 0 \land s^{2} = -delta\right) \Rightarrow \left(\operatorname{finite}\left(z\right) \Leftrightarrow \left(\left(\left(z = 1 \lor z = -1\right) \lor z = \frac{2 \cdot t - b}{s}\right) \lor z = -\frac{2 \cdot t - b}{s}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.finite_order_iff_square_neg_discriminant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients lie in a field.

This is Omega.QuadPoly.isOfFinOrder_iff_of_sq_eq_neg_discr.

**Theorem 1.4 (The elements of finite order when −3δ is a square).**

$${(\forall s, z, \left(s \ne 0 \land s^{2} = -\left(3 \cdot delta\right)\right) \Rightarrow \left(\operatorname{finite}\left(z\right) \Leftrightarrow \left(\left(z = 1 \lor z = -1\right) \lor \left(\left(\operatorname{tr}\left(z\right) = 1 \lor \operatorname{tr}\left(z\right) = -1\right) \land \left(\operatorname{linear}\left(z\right) = \frac{3}{s} \lor \operatorname{linear}\left(z\right) = -\frac{3}{s}\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.finite_order_iff_square_neg_three_discriminant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients lie in a field, and linear(z) is the coefficient of t.

This is Omega.QuadPoly.isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr.

**Theorem 1.5 (Two algebras over the rational numbers).**

$$\left(\operatorname{integrallyClosed}\left(Z, Q\right) \land \left(i^{2} = -1 \Rightarrow {(\forall z, \operatorname{finite}\left(z\right) \Leftrightarrow \left(\left(\left(z = 1 \lor z = -1\right) \lor z = i\right) \lor z = -i\right))}\right)\right) \land \left(t^{2} = t - 1 \Rightarrow {(\forall z, \operatorname{finite}\left(z\right) \Leftrightarrow \left(\left(\left(\left(\left(z = 1 \lor z = -1\right) \lor z = t\right) \lor z = -t\right) \lor z = t - 1\right) \lor z = 1 - t\right))}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.rational_finite_order_lists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause says that the integers are integrally closed in the rational numbers. In the second clause z = x + yi, and in the third one z = x + yt, with rational x and y.

The clauses are Omega.FiniteRatio.integersClosed, Omega.QuadPoly.rational_gaussian_isOfFinOrder_iff and rational_eisenstein_isOfFinOrder_iff.

## References

- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.finite_order_iff_square_neg_discriminant`
- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.finite_order_iff_square_neg_three_discriminant`
- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.order_classification`
- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.order_exists_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/FiniteOrders.rational_finite_order_lists`
