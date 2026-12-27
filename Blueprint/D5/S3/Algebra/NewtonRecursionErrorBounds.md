# Error bounds for the recursion from power sums to coefficients

## Abstract

The coefficients and values that the recursion of Newton gives for reported power sums have error bounds computed from the report, and these bounds are attained in every degree.

newton(d, p, c) says that c(0) = 1 and that k c(k) = -(p(0) c(k-1) + ... + p(k-1) c(0)) for every k from 1 to d. So c consists of the coefficients of the monic polynomial whose roots have the power sums p. majorant(d, e, B) says that B(0) = 1 and that k B(k) is at least e(0) B(k-1) + ... + e(k-1) B(0) for every k from 1 to d, and exact(d, e, B) that equality holds.

bound(B, m, k) = B(1) m(k-1) + ... + B(k) m(0). near(f, g, e) says that the absolute value of f(i) - g(i) is at most e(i) for i < d, and size(h, m) that the absolute value of h(i) is at most m(i) for i < d. poly(c, x) is the value at x of the polynomial with the coefficients c, leading one first, up to the index d. unit is the sequence 1, 0, 0, and so on.

All numbers are integers. A rational report is covered after multiplying every power sum of order k (the term with index k-1), every coefficient with index k and their bounds by the k-th power of a common denominator, and the points x and y by that denominator. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The error of each coefficient).**

$${(\forall d, p, q, c, h, e, B, m, \left(\left(\left(\left(\operatorname{newton}\left(d, p, c\right) \land \operatorname{newton}\left(d, q, h\right)\right) \land \operatorname{majorant}\left(d, e, B\right)\right) \land \operatorname{near}\left(p, q, e\right)\right) \land \operatorname{size}\left(h, m\right)\right) \Rightarrow {(\forall k, k \le d \Rightarrow \left|\operatorname{c}\left(k\right) - \operatorname{h}\left(k\right)\right| \le \operatorname{bound}\left(B, m, k\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/NewtonRecursionErrorBounds.coefficient_error_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients c belong to the exact power sums p, and h is computed from the report q.

This is Omega.NewtonErrorBounds.coefficient_error.

**Theorem 1.2 (The error of the value).**

$${(\forall d, p, q, c, h, e, B, m, x, y, \left(\left(\left(\left(\left(\operatorname{newton}\left(d, p, c\right) \land \operatorname{newton}\left(d, q, h\right)\right) \land \operatorname{majorant}\left(d, e, B\right)\right) \land \operatorname{near}\left(p, q, e\right)\right) \land \operatorname{size}\left(h, m\right)\right) \land \left|x\right| \le y\right) \Rightarrow \left|\operatorname{poly}\left(c, x\right) - \operatorname{poly}\left(h, x\right)\right| \le \operatorname{poly}\left(\operatorname{bound}\left(B, m\right), y\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/NewtonRecursionErrorBounds.value_error_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound is the value of a polynomial with the coefficient bounds as coefficients.

This is Omega.NewtonErrorBounds.value_error.

**Theorem 1.3 (The first two bounds).**

$${(\forall e, B, m, \left(\left(\operatorname{B}\left(0\right) = 1 \land \operatorname{m}\left(0\right) = 1\right) \land \operatorname{exact}\left(2, e, B\right)\right) \Rightarrow \left(\left(\operatorname{bound}\left(B, m, 1\right) = \operatorname{e}\left(0\right) \land \operatorname{bound}\left(B, m, 2\right) = \operatorname{m}\left(1\right) \cdot \operatorname{e}\left(0\right) + \operatorname{B}\left(2\right)\right) \land 2 \cdot \operatorname{B}\left(2\right) = \operatorname{e}\left(0\right)^{2} + \operatorname{e}\left(1\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/NewtonRecursionErrorBounds.first_two_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square of the first error belongs to the second bound.

This is Omega.NewtonErrorBounds.first_bounds.

**Theorem 1.4 (The bounds are attained in every degree).**

$${(\forall d, e, B, \left(\operatorname{B}\left(0\right) = 1 \land \operatorname{exact}\left(d, e, B\right)\right) \Rightarrow \left(\left(\operatorname{newton}\left(d, -e, B\right) \land \operatorname{newton}\left(d, 0, unit\right)\right) \land {(\forall k, \operatorname{B}\left(k\right) - \operatorname{unit}\left(k\right) = \operatorname{bound}\left(B, unit, k\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/NewtonRecursionErrorBounds.coefficient_bounds_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The report is zero and the exact power sums are the numbers -e(i). If all e(i) are nonnegative, this pair satisfies the assumptions of the first theorem, so the bounds cannot be lowered.

This is Omega.NewtonErrorBounds.bounds_attained.

## References

- Truth anchor: `D5/S3/Algebra/NewtonRecursionErrorBounds.coefficient_bounds_attained`
- Truth anchor: `D5/S3/Algebra/NewtonRecursionErrorBounds.coefficient_error_bound`
- Truth anchor: `D5/S3/Algebra/NewtonRecursionErrorBounds.first_two_bounds`
- Truth anchor: `D5/S3/Algebra/NewtonRecursionErrorBounds.value_error_bound`
