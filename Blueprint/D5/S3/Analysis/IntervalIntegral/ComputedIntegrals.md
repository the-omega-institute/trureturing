# Integrals of polynomials, Lipschitz functions and the reciprocal

## Abstract

Integrals of rational polynomials, of Lipschitz functions and of the reciprocal are computed streams of rational intervals of stated width.

A polynomial p is a finite list of rational coefficients with the value val(p, x) at x, the interval value horner(p, I) on I and the antiderivative anti(p) taken term by term, with constant term zero. slope(p, a, b) is a bound of the slopes of p on [a, b] computed from the coefficients.

enc(F, a, b, n) cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F there. integral(F, a, b) reads these enclosures at computed levels. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide, and mem(x, J) that x lies in J.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The enclosures of the integral of a polynomial).**

$${(\forall p, a, b, a \le b \Rightarrow \left(\operatorname{nested}\left(\operatorname{enc}\left(p, a, b\right)\right) \land {(\forall n, \operatorname{width}\left(\operatorname{enc}\left(p, a, b, n\right)\right) \le \frac{\operatorname{slope}\left(p, a, b\right) \cdot \left(b - a\right)^{2}}{2^{n}} \land \operatorname{mem}\left(\operatorname{val}\left(\operatorname{anti}\left(p\right), b\right) - \operatorname{val}\left(\operatorname{anti}\left(p\right), a\right), \operatorname{enc}\left(p, a, b, n\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.polynomial_enclosures` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

enc(p, a, b, n) uses the nested form of p as the interval extension.

These are Omega.Integral.nested_enclosure_horner, abs_width_enclosure_horner_le and antiderivative_mem_enclosure_horner.

**Theorem 1.2 (The integral of a polynomial is the increment of the antiderivative).**

$${(\forall p, a, b, a \le b \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{integral}\left(p, a, b\right)\right) \land {(\forall x, {(\forall k, \operatorname{mem}\left(x, \operatorname{integral}\left(p, a, b, k\right)\right))} \Leftrightarrow x = \operatorname{val}\left(\operatorname{anti}\left(p\right), b\right) - \operatorname{val}\left(\operatorname{anti}\left(p\right), a\right))}\right) \land {(\forall x, \operatorname{der}\left(1, \operatorname{anti}\left(p\right), x\right) = \operatorname{val}\left(p, x\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.polynomial_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The only rational number in all intervals is the increment of the antiderivative. der(1, q, x) is the first derivative.

These are Omega.Integral.isDyadic_polynomialIntegral, mem_polynomialIntegral_iff and Omega.RatioPolynomial.derivativeAt_antiderivative.

**Theorem 1.3 (Every extension of a polynomial has the same integral).**

$${(\forall p, F, a, b, \left(\left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \land \operatorname{extends}\left(F, p, a, b\right)\right) \Rightarrow {(\forall x, {(\forall k, \operatorname{mem}\left(x, \operatorname{integral}\left(F, a, b, k\right)\right))} \Leftrightarrow x = \operatorname{val}\left(\operatorname{anti}\left(p\right), b\right) - \operatorname{val}\left(\operatorname{anti}\left(p\right), a\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.extension_of_polynomial_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

extends(F, p, a, b) says that F contains p(x) at every rational x between a and b.

This is Omega.Integral.mem_integral_iff.

**Theorem 1.4 (The integral of a function with a Lipschitz constant).**

$${(\forall f, a, b, L, \left(\left(a \le b \land 0 \le L\right) \land \operatorname{lipschitz}\left(f, L, a, b\right)\right) \Rightarrow \left(\left({(\forall I, \operatorname{inside}\left(I, \operatorname{interval}\left(a, b\right)\right) \Rightarrow {(\forall x, \operatorname{inside}\left(\operatorname{interval}\left(x, x\right), I\right) \Rightarrow \operatorname{mem}\left(\operatorname{f}\left(x\right), \operatorname{hull}\left(f, L, I\right)\right))})} \land \operatorname{dyadic}\left(\operatorname{integral}\left(\operatorname{hull}\left(f, L\right), a, b\right)\right)\right) \land {(\forall n, \operatorname{width}\left(\operatorname{enc}\left(\operatorname{hull}\left(f, L\right), a, b, n\right)\right) = \frac{L \cdot \left(b - a\right)^{2}}{2^{n}})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.lipschitz_function_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

lipschitz(f, L, a, b) says that the absolute value of f(x) - f(y) is at most L times that of x - y for rational x and y between a and b. For I = [u, v] the interval hull(f, L, I) has the centre (f(u) + f(v))/2 and the width L(v - u).

These are Omega.Integral.mem_lipschitzValue and lipschitz_integral.

**Theorem 1.5 (The Lipschitz condition is necessary).**

$${(\forall F, M, \operatorname{linearWidth}\left(F, M\right) \Rightarrow \operatorname{lipschitz}\left(\operatorname{pointValue}\left(F\right), M, D\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.lipschitz_condition_of_linear_width` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

pointValue(F) sends x to the value of F at the interval [x, x].

This is Omega.Integral.lipschitz_of_factor.

**Theorem 1.6 (The integral of the reciprocal).**

$${(\forall a, b, \left(0 < a \land a \le b\right) \Rightarrow \left(\left(\operatorname{nested}\left(\operatorname{enc}\left(inverse, a, b\right)\right) \land {(\forall n, \operatorname{width}\left(\operatorname{enc}\left(inverse, a, b, n\right)\right) = \frac{\left(b - a\right)^{2}}{a \cdot b \cdot 2^{n}})}\right) \land \operatorname{dyadic}\left(\operatorname{integral}\left(inverse, a, b\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.reciprocal_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

inverse is the interval extension [1/v, 1/u] of the reciprocal for 0 < u and u at most v.

These are Omega.Integral.reciprocal_enclosure and isDyadic_reciprocal.

## References

- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.extension_of_polynomial_integral`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.lipschitz_condition_of_linear_width`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.lipschitz_function_integral`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.polynomial_enclosures`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.polynomial_integral`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ComputedIntegrals.reciprocal_integral`
