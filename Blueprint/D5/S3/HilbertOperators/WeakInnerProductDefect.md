# Weak inner-product defect

## Abstract

Weak pairing limits bound the squared inner-product defect by residual norm losses.

**Theorem 1.1 (The weak pairing defect is bounded by the product of squared norm deficits).**

Lean statement: `D5/S3/HilbertOperators/WeakInnerProductDefect.weak_inner_product_defect`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/WeakInnerProductDefect.weak_inner_product_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume two vector families have the given opposite-oriented weak scalar pairings, squared norm limits A and B, and an inner-product limit c along a nontrivial filter.

The squared norm of the residual pairing limit is bounded by the product of the two limiting squared norm deficits. Expand both residuals, apply Cauchy-Schwarz, and pass the inequality through the limits.

For weak Galerkin propagator limits the residual norm deficits are escaped occupation squared norms.

## References

- Truth anchor: `D5/S3/HilbertOperators/WeakInnerProductDefect.weak_inner_product_defect`
