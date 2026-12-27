# Rational polynomials and their derivatives on interval streams

## Abstract

A rational polynomial and all its divided-power derivatives act on interval streams after a computed shift of levels, and the Taylor formula with its error term holds level by level for a point and a step given by streams.

A sequence I assigns to each level k an interval I(k) with rational endpoints. dyadic(I) says that the intervals are ordered, nested and at most 2^-k wide at level k, and overlap(I, J) that I(k) and J(k) overlap at every level. later(s, I) has level k + s of I as its level k.

eval(p, I) has the interval value of p on I(k) at level k. shift(p, I) is a number of levels computed from the coefficients of p and the first interval of I. coef(n, p) is the list of the coefficients of the divided-power derivative der(n, p, x) of order n, and quo(n, p, x, h) is the Taylor quotient. taylorOn(n, p, I, H) is the interval Taylor polynomial with the terms below degree n at the points of I and the steps in H, and horner(q, L) the interval value of q on L.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Polynomials are functions on interval streams).**

$${(\forall p, I, J, \left(\left(\operatorname{dyadic}\left(I\right) \land \operatorname{dyadic}\left(J\right)\right) \land \operatorname{overlap}\left(I, J\right)\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{later}\left(\operatorname{shift}\left(p, I\right), \operatorname{eval}\left(p, I\right)\right)\right) \land \operatorname{dyadic}\left(\operatorname{later}\left(\operatorname{shift}\left(p, J\right), \operatorname{eval}\left(p, J\right)\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{later}\left(\operatorname{shift}\left(p, I\right), \operatorname{eval}\left(p, I\right)\right), \operatorname{later}\left(\operatorname{shift}\left(p, J\right), \operatorname{eval}\left(p, J\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialEvaluation.polynomial_respects_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number of extra levels depends on the stream, so the two sides may be read from different levels.

This is Omega.RatioPolynomial.evaluate_respects_overlap.

**Theorem 1.2 (Derivatives of every order along a stream).**

$${(\forall n, p, I, \operatorname{dyadic}\left(I\right) \Rightarrow \left(\operatorname{dyadic}\left(\operatorname{eval}\left(\operatorname{coef}\left(n, p\right), \operatorname{later}\left(\operatorname{shift}\left(\operatorname{coef}\left(n, p\right), I\right), I\right)\right)\right) \land {(\forall k, x, \operatorname{mem}\left(x, \operatorname{later}\left(\operatorname{shift}\left(\operatorname{coef}\left(n, p\right), I\right), I, k\right)\right) \Rightarrow \left(\operatorname{mem}\left(\operatorname{der}\left(n, p, x\right), \operatorname{eval}\left(\operatorname{coef}\left(n, p\right), \operatorname{later}\left(\operatorname{shift}\left(\operatorname{coef}\left(n, p\right), I\right), I\right), k\right)\right) \land {(\forall h, \operatorname{mem}\left(x + h, \operatorname{later}\left(\operatorname{shift}\left(\operatorname{coef}\left(n, p\right), I\right), I, k\right)\right) \Rightarrow \operatorname{mem}\left(\operatorname{quo}\left(n, p, x, h\right), \operatorname{eval}\left(\operatorname{coef}\left(n, p\right), \operatorname{later}\left(\operatorname{shift}\left(\operatorname{coef}\left(n, p\right), I\right), I\right), k\right)\right))}\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialEvaluation.derivative_streams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here later(s, I, k) is level k of later(s, I). The Taylor quotient of order one is the difference quotient.

These are Omega.RatioPolynomial.isDyadic_derivativeAt and quotient_mem_derivativeAt_values.

**Theorem 1.3 (Difference quotients lie in the derivative stream).**

$${(\forall p, I, k, x, h, \left(\left(\operatorname{mem}\left(x, \operatorname{later}\left(\operatorname{shift}\left(\operatorname{coef}\left(1, p\right), I\right), I, k\right)\right) \land \operatorname{mem}\left(x + h, \operatorname{later}\left(\operatorname{shift}\left(\operatorname{coef}\left(1, p\right), I\right), I, k\right)\right)\right) \land h \ne 0\right) \Rightarrow \operatorname{mem}\left(\frac{\operatorname{val}\left(p, x + h\right) - \operatorname{val}\left(p, x\right)}{h}, \operatorname{eval}\left(\operatorname{coef}\left(1, p\right), \operatorname{later}\left(\operatorname{shift}\left(\operatorname{coef}\left(1, p\right), I\right), I\right), k\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialEvaluation.difference_quotient_in_derivative_stream` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here later(s, I, k) is level k of later(s, I). The quotient is taken at rational points with a step other than zero.

These are Omega.RatioPolynomial.quotient_one_eq, quotient_mem_derivativeAt_values and Omega.RatioInterval.mem_congr.

**Theorem 1.4 (The Taylor formula for points and steps known by intervals).**

$${(\forall n, p, {(\forall I, H, L, x, h, \left(\left(\left(\operatorname{mem}\left(x, I\right) \land \operatorname{mem}\left(h, H\right)\right) \land \operatorname{mem}\left(x, L\right)\right) \land \operatorname{mem}\left(x + h, L\right)\right) \Rightarrow \operatorname{mem}\left(\operatorname{val}\left(p, x + h\right), \operatorname{taylorOn}\left(n, p, I, H\right) + H^{n} \cdot \operatorname{horner}\left(\operatorname{coef}\left(n, p\right), L\right)\right))} \land {(\forall I, H, L, \left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(H\right)\right) \land \operatorname{inside}\left(I, L\right)\right) \land \operatorname{inside}\left(I + H, L\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{eval}\left(p, I + H\right), \operatorname{taylorOn}\left(n, p, I, H\right) + H^{n} \cdot \operatorname{horner}\left(\operatorname{coef}\left(n, p\right), L\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialEvaluation.taylor_formula_along_streams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the second clause I, H and L are sequences, and inside(I, L) and inside(I + H, L) hold at every level. coef(n, p) belongs to the divided-power derivative of order n. The points and steps may be known through intervals only.

These are Omega.RatioPolynomial.value_mem_intervalTaylor and overlap_evaluate_add.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialEvaluation.derivative_streams`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialEvaluation.difference_quotient_in_derivative_stream`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialEvaluation.polynomial_respects_overlap`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialEvaluation.taylor_formula_along_streams`
