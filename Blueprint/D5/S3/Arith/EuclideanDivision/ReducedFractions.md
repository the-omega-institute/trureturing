# Fractions in lowest terms and squares of fractions

## Abstract

Lowest terms by the greatest common divisor, and square roots that are no fraction.

Fractions occur in denominator-cleared form: a/b and s/r agree when ar = sb. All letters stand for natural numbers, except that n and m in the second theorem are integers. The quotient quot(r, g) rounds down; wherever it occurs here the division is exact.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The denominator in lowest terms).**

$${(\forall s, r, b, 0 < r \Rightarrow \left({(\exists a, \left(0 < b \land \operatorname{gcd}\left(a, b\right) = 1\right) \land a \cdot r = s \cdot b)} \Leftrightarrow b = \operatorname{quot}\left(r, \operatorname{gcd}\left(s, r\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ReducedFractions.reduced_denominator_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equivalence says that a form of s/r in lowest terms exists and that every such form has the same denominator r/gcd(s, r).

This is Omega.Arithmetic.reduced_den_iff.

**Theorem 1.2 (The form in lowest terms of a signed ratio).**

$${(\forall n, m, r, b, g, \left(\left(0 < r \land \operatorname{gcd}\left(\left|m\right|, b\right) = 1\right) \land g = \operatorname{gcd}\left(\left|n\right|, r\right)\right) \Rightarrow \left(m \cdot r = n \cdot b \Leftrightarrow \left(b = \operatorname{quot}\left(r, g\right) \land m \cdot g = n\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ReducedFractions.signed_reduced_form_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here n and m are integers, and g is the greatest common divisor of the absolute value of n and r.

This is Omega.Arithmetic.int_same_ratio_iff_reduced.

**Theorem 1.3 (A number is no square exactly when its root is no fraction).**

$${(\forall D, {(\forall q, q^{2} \ne D)} \Leftrightarrow {(\forall m, n, m^{2} = D \cdot n^{2} \Rightarrow n = 0)})} \land {(\forall m, n, m^{2} = 2 \cdot n^{2} \Rightarrow n = 0)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ReducedFractions.nonsquare_iff_no_fraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second clause is the case D = 2. It says that no fraction has square 2.

These are Omega.Arithmetic.nonsquare_iff and eq_zero_of_square_eq_two_mul_square.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/ReducedFractions.nonsquare_iff_no_fraction`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/ReducedFractions.reduced_denominator_iff`
- Truth anchor: `D5/S3/Arith/EuclideanDivision/ReducedFractions.signed_reduced_form_iff`
