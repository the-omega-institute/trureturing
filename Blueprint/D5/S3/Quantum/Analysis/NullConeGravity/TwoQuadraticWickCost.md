# The Wick cost of two positive quadratics

## Abstract

Two positive quadratic probes have a sharp joint centered Wick cost in whitened canonical coordinates.

**Theorem 1.1 (The sharp joint centered cost after whitening).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/TwoQuadraticWickCost.two_quadratic_cost`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/TwoQuadraticWickCost.two_quadratic_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a nondegenerate canonical pair, the two quadratic matrices are diagonal with entries given by the positive square root of g twice and by positive u and v. Normalize the centered covariance to make its determinant lower bound one. The determinant compatibility law is reused from the opposite-shear covariance calculation.

To obtain the minimum, take the square root of the sum of (g minus uv) squared and g times (u plus v) squared. Subtract (g plus uv), then multiply the entire difference by the squared commutator magnitude. The proof balances the weighted diagonal terms while keeping determinant uncertainty.

Equality requires zero cross covariance, unit determinant and equality of the two weighted diagonal squares. A positive diagonal covariance attains the bound, which vanishes exactly when u equals v.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/TwoQuadraticWickCost.two_quadratic_cost`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/TwoClockWickCost](TwoClockWickCost.md)
