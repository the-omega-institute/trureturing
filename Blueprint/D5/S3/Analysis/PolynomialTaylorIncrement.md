# Finite increments of rational polynomials with an exact error

## Abstract

The error of a Taylor polynomial of a rational polynomial at a finite step is the power of the step times an explicit quotient, and on an interval with different ends a rational interval J satisfies the error bound h^n J for all nonzero steps exactly when it contains the divided-power derivative of order n at every rational point.

A polynomial p is a finite list of rational coefficients. val(p, x) is its value at the rational number x, and der(n, p, x) is its divided-power derivative of order n at x, the ordinary derivative of order n divided by n!. The Taylor quotient quo(n, p, x, h) is a polynomial expression in x and h that is also defined for h = 0.

mem(z, J) says that z lies between the two endpoints of the interval J, in whichever order these are given, and interval(x, y) has the endpoints x and y. The list coef(n, p) has the coefficients of the divided-power derivative of order n. horner(q, I) and powerSum(q, I) are the interval values of q on I in nested form and as a sum of powers. The list absolute(p) has the absolute values of the coefficients of p.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The exact error of a second-order jet).**

$${(\forall p, x, h, \operatorname{jet}\left(p, x\right) = \operatorname{triple}\left(\operatorname{val}\left(p, x\right), \operatorname{der}\left(1, p, x\right), \operatorname{der}\left(2, p, x\right)\right) \land \operatorname{val}\left(p, x + h\right) - \operatorname{predict}\left(\operatorname{jet}\left(p, x\right), h\right) = h^{3} \cdot \operatorname{quo}\left(3, p, x, h\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PolynomialTaylorIncrement.jet_prediction_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

triple(u, v, w) is the jet with these three coefficients, and predict evaluates a jet at the step h. For the step zero both sides of the last equation are zero.

These are Omega.RatioPolynomial.jet_equivalent and value_sub_predict_jet.

**Theorem 1.2 (An interval for the error of a second-order jet).**

$${(\forall p, x, h, {(\forall J, {(\forall y, \operatorname{mem}\left(y, \operatorname{interval}\left(x, x + h\right)\right) \Rightarrow \operatorname{mem}\left(\operatorname{der}\left(3, p, y\right), J\right))} \Rightarrow \operatorname{mem}\left(\operatorname{val}\left(p, x + h\right) - \operatorname{predict}\left(\operatorname{jet}\left(p, x\right), h\right), h^{3} \cdot J\right))} \land {(\forall I, \left(\operatorname{mem}\left(x, I\right) \land \operatorname{mem}\left(x + h, I\right)\right) \Rightarrow \operatorname{mem}\left(\operatorname{val}\left(p, x + h\right) - \operatorname{predict}\left(\operatorname{jet}\left(p, x\right), h\right), h^{3} \cdot \operatorname{horner}\left(\operatorname{coef}\left(3, p\right), I\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PolynomialTaylorIncrement.jet_prediction_enclosure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

horner(coef(3, p), I) is the interval value in nested form of the third divided-power derivative on I. The condition in the first clause runs over the rational points between x and x + h only. h may be negative.

These are Omega.RatioPolynomial.value_sub_predict_jet_mem and value_sub_predict_jet_mem_horner.

**Theorem 1.3 (The Taylor formula of every order with its error).**

$${(\forall n, p, x, h, \left(\operatorname{val}\left(p, x + h\right) = \operatorname{taylor}\left(n, p, x, h\right) + h^{n} \cdot \operatorname{quo}\left(n, p, x, h\right) \land {(\forall J, {(\forall y, \operatorname{mem}\left(y, \operatorname{interval}\left(x, x + h\right)\right) \Rightarrow \operatorname{mem}\left(\operatorname{der}\left(n, p, y\right), J\right))} \Rightarrow \operatorname{mem}\left(\operatorname{err}\left(n, p, x, h\right), h^{n} \cdot J\right))}\right) \land {(\forall I, \left(\operatorname{mem}\left(x, I\right) \land \operatorname{mem}\left(x + h, I\right)\right) \Rightarrow \left(\operatorname{mem}\left(\operatorname{err}\left(n, p, x, h\right), h^{n} \cdot \operatorname{horner}\left(\operatorname{coef}\left(n, p\right), I\right)\right) \land \operatorname{mem}\left(\operatorname{err}\left(n, p, x, h\right), h^{n} \cdot \operatorname{powerSum}\left(\operatorname{coef}\left(n, p\right), I\right)\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PolynomialTaylorIncrement.taylor_error_enclosure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

taylor(n, p, x, h) is the sum of the terms der(i, p, x) h^i with i < n, and err(n, p, x, h) is p(x + h) minus this sum.

These are Omega.RatioPolynomial.value_add_eq, error_mem, error_mem_horner and error_mem_powerSum.

**Theorem 1.4 (The condition on the derivative is necessary).**

$${(\forall n, p, I, J, \operatorname{lower}\left(I\right) \ne \operatorname{upper}\left(I\right) \Rightarrow \left({(\forall x, h, \left(\left(\operatorname{mem}\left(x, I\right) \land \operatorname{mem}\left(x + h, I\right)\right) \land h \ne 0\right) \Rightarrow \operatorname{mem}\left(\operatorname{err}\left(n, p, x, h\right), h^{n} \cdot J\right))} \Leftrightarrow {(\forall y, \operatorname{mem}\left(y, I\right) \Rightarrow \operatorname{mem}\left(\operatorname{der}\left(n, p, y\right), J\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PolynomialTaylorIncrement.taylor_error_enclosure_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

err(n, p, x, h) is the Taylor error of order n. If the two ends of I agree, no step other than zero is available and the condition on the left holds for every J.

This is Omega.RatioPolynomial.error_mem_iff.

**Theorem 1.5 (A bound computed from the coefficients).**

$${(\forall n, {(\forall p, x, h, X, \left(\left|x\right| \le X \land \left|x + h\right| \le X\right) \Rightarrow \left|\operatorname{err}\left(n, p, x, h\right)\right| \le \left|h^{n}\right| \cdot \operatorname{der}\left(n, \operatorname{absolute}\left(p\right), X\right))} \land {(\forall c, x, h, \operatorname{err}\left(n, \operatorname{monomial}\left(n, c\right), x, h\right) = h^{n} \cdot c)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PolynomialTaylorIncrement.taylor_error_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

err(n, p, x, h) is the Taylor error of order n, and monomial(n, c) the polynomial c X^n.

These are Omega.RatioPolynomial.abs_error_le and error_monomial.

**Theorem 1.6 (The error of the centred second difference).**

$${(\forall x, h, h \ne 0 \Rightarrow \left(\left({(\forall p, J, {(\forall y, \operatorname{mem}\left(y, \operatorname{interval}\left(x - h, x + h\right)\right) \Rightarrow \operatorname{mem}\left(\operatorname{der}\left(4, p, y\right), J\right))} \Rightarrow \operatorname{mem}\left(\frac{\operatorname{second}\left(p, x, h\right)}{h^{2}} - 2 \cdot \operatorname{der}\left(2, p, x\right), h^{2} \cdot \left(J + J\right)\right))} \land {(\forall p, X, \left|x\right| + \left|h\right| \le X \Rightarrow \left|\frac{\operatorname{second}\left(p, x, h\right)}{h^{2}} - 2 \cdot \operatorname{der}\left(2, p, x\right)\right| \le 2 \cdot \operatorname{der}\left(4, \operatorname{absolute}\left(p\right), X\right) \cdot h^{2})}\right) \land {(\forall c, \frac{\operatorname{second}\left(\operatorname{monomial}\left(4, c\right), x, h\right)}{h^{2}} - 2 \cdot \operatorname{der}\left(2, \operatorname{monomial}\left(4, c\right), x\right) = 2 \cdot c \cdot h^{2})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PolynomialTaylorIncrement.second_difference_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

second(p, x, h) = p(x + h) - 2 p(x) + p(x - h), and 2 der(2, p, x) is the ordinary second derivative. The last clause shows that the factor h^2 cannot be improved.

These are Omega.RatioPolynomial.secondDifference_div_sub_mem, abs_secondDifference_div_sub_le_explicit and secondDifference_div_sub_monomial.

## References

- Truth anchor: `D5/S3/Analysis/PolynomialTaylorIncrement.jet_prediction_enclosure`
- Truth anchor: `D5/S3/Analysis/PolynomialTaylorIncrement.jet_prediction_error`
- Truth anchor: `D5/S3/Analysis/PolynomialTaylorIncrement.second_difference_error`
- Truth anchor: `D5/S3/Analysis/PolynomialTaylorIncrement.taylor_error_bound`
- Truth anchor: `D5/S3/Analysis/PolynomialTaylorIncrement.taylor_error_enclosure`
- Truth anchor: `D5/S3/Analysis/PolynomialTaylorIncrement.taylor_error_enclosure_iff`
