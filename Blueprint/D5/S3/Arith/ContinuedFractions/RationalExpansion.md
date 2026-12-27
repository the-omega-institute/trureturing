# The continued fraction of a finite ratio

## Abstract

The convergent list of a finite ratio: its recursion, exact members and length bounds.

The letters x, y and z stand for exact finite ratios of any sign with positive denominators. They are compared by value, and they need not be in lowest terms. The list coefficients(x) starts with floor(x) and goes on with the quotients of the Euclidean algorithm. The list convergents(x) is computed from the back: it consists of floor(x) and, if x is no integer, of the numbers floor(x) + 1/z for the convergents z of the reciprocal of the fractional part.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The recursion of the convergent list).**

$${(\forall x, \left(\left(\left(\operatorname{floor}\left(x\right) + \operatorname{fract}\left(x\right) = x \land 0 \le \operatorname{fract}\left(x\right)\right) \land \operatorname{fract}\left(x\right) < 1\right) \land \left(\operatorname{fract}\left(x\right) = 0 \Rightarrow \operatorname{convergents}\left(x\right) = \operatorname{list}\left(\operatorname{floor}\left(x\right)\right)\right)\right) \land \left(\operatorname{fract}\left(x\right) \ne 0 \Rightarrow \operatorname{convergents}\left(x\right) = \operatorname{cons}\left(\operatorname{floor}\left(x\right), \operatorname{map}\left(\operatorname{step}\left(\operatorname{floor}\left(x\right)\right), \operatorname{convergents}\left(\operatorname{fract}\left(x\right)^{-1}\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/RationalExpansion.convergent_recursion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here floor(x) is an integer, list(c) has the single entry c, cons puts a first entry in front of a list, and step(c) sends z to c + 1/z.

These are Omega.Arithmetic.ContinuedFraction.floor_add_fract, fract_bounds and convergents_recursion.

**Theorem 1.2 (The coefficients belong to the value).**

$${(\forall x, y, \operatorname{coefficients}\left(x\right) = \operatorname{coefficients}\left(y\right) \Leftrightarrow x = y)} \land {(\forall x, \operatorname{convergent}\left(\operatorname{coefficients}\left(x\right)\right) = x)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/RationalExpansion.coefficients_determine_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The convergent of a list is the ratio of its last numerator and denominator in the recurrence of Euler and Wallis.

These are Omega.Arithmetic.ContinuedFraction.coefficients_eq_iff and convergent_coefficients.

**Theorem 1.3 (The members are the Euler-Wallis convergents).**

$${(\forall x, z, \operatorname{mem}\left(z, \operatorname{convergents}\left(x\right)\right) \Leftrightarrow {(\exists s, \left(\left(s \ne \operatorname{list}\left(\right) \land {(\exists t, \operatorname{append}\left(s, t\right) = \operatorname{coefficients}\left(x\right))}\right) \land \operatorname{num}\left(z\right) = \operatorname{numerator}\left(s\right)\right) \land \operatorname{den}\left(z\right) = \operatorname{denominator}\left(s\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/RationalExpansion.mem_convergents_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The list s runs through the nonempty prefixes of the coefficients of x. Its last numerator and denominator are numerator(s) and denominator(s). The ratio z has exactly this numerator and denominator, not only the same value.

This is Omega.Arithmetic.ContinuedFraction.mem_convergents_iff.

**Theorem 1.4 (The length of the convergent list).**

$${(\forall x, d, d = \operatorname{reducedDen}\left(x\right) \Rightarrow \left(\operatorname{length}\left(\operatorname{convergents}\left(x\right)\right) \le 2 \cdot \operatorname{floorLog}\left(d\right) + 1 \land \operatorname{F}\left(\operatorname{length}\left(\operatorname{convergents}\left(x\right)\right) + 1\right) \le d\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/RationalExpansion.convergent_length_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here d is the denominator of x in lowest terms, floorLog(d) is the logarithm of d to base 2, rounded down, and F is the Fibonacci sequence with F(0) = 0 and F(1) = 1.

These are Omega.Arithmetic.ContinuedFraction.length_convergents_le_log and fibonacci_length_convergents_le.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/RationalExpansion.coefficients_determine_ratio`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/RationalExpansion.convergent_length_bounds`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/RationalExpansion.convergent_recursion`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/RationalExpansion.mem_convergents_iff`
