# Continuants as matrix products

## Abstract

Continuants with integer coefficients are products of two by two integer matrices.

The coefficients are integers of any sign. The matrix M(a) has rows a, 1 and 1, 0, and mat(a, b, c, d) is the matrix with rows a, b and c, d. The letter n stands for a natural number and s for a finite list of integers with length(s) entries.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The product of the first coefficient matrices).**

$${(\forall a, p, q, \left(\left(\left(\left(\operatorname{p}\left(0\right) = 0 \land \operatorname{p}\left(1\right) = 1\right) \land \operatorname{q}\left(0\right) = 1\right) \land \operatorname{q}\left(1\right) = 0\right) \land {(\forall n, \operatorname{p}\left(n + 2\right) = \operatorname{a}\left(n\right) \cdot \operatorname{p}\left(n + 1\right) + \operatorname{p}\left(n\right) \land \operatorname{q}\left(n + 2\right) = \operatorname{a}\left(n\right) \cdot \operatorname{q}\left(n + 1\right) + \operatorname{q}\left(n\right))}\right) \Rightarrow {(\forall n, \operatorname{prefix}\left(a, n\right) = \operatorname{mat}\left(\operatorname{p}\left(n + 1\right), \operatorname{p}\left(n\right), \operatorname{q}\left(n + 1\right), \operatorname{q}\left(n\right)\right) \land \operatorname{det}\left(\operatorname{prefix}\left(a, n\right)\right) = \left(-1\right)^{n})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/CoefficientMatrices.prefix_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here a, p and q are sequences of integers, and prefix(a, n) is the product of M(a(0)), …, M(a(n-1)) in this order. The sequences p and q are the numerators and denominators of Euler and Wallis with indices raised by two.

These are Omega.Arithmetic.ContinuedFraction.prefixProduct_eq and prefixProduct_det.

**Theorem 1.2 (The continuants of a list).**

$${(\forall s, \operatorname{continuants}\left(s\right) = \operatorname{matrixProduct}\left(s\right) \land \operatorname{det}\left(\operatorname{continuants}\left(s\right)\right) = \left(-1\right)^{\operatorname{length}\left(s\right)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/CoefficientMatrices.list_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matrix continuants(s) is computed by the recurrence. Its first column holds the last numerator and denominator and its second column the previous ones. The matrix matrixProduct(s) is the product of the matrices M(a) for the entries a of s in order.

These are Omega.Arithmetic.ContinuedFraction.continuants_eq_matrixProduct and continuants_det.

**Theorem 1.3 (The last numerator and denominator are coprime).**

$${(\forall s, \operatorname{gcd}\left(\left|\operatorname{numerator}\left(s\right)\right|, \left|\operatorname{denominator}\left(s\right)\right|\right) = 1)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/CoefficientMatrices.list_coprime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here numerator(s) and denominator(s) are the entries in the first column of continuants(s).

This is Omega.Arithmetic.ContinuedFraction.continuants_coprime.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/CoefficientMatrices.list_coprime`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/CoefficientMatrices.list_product`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/CoefficientMatrices.prefix_product`
