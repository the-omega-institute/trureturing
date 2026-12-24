# Weighted frozen Jacobi obstruction

## Abstract

The doubled Laurent frequency detects a Jacobi defect when the material mean is frozen.

**Theorem 1.1 (The doubled coefficient of the frozen cyclic sum).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/WeightedFrozenJacobi.weighted_frozen_jacobi`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/WeightedFrozenJacobi.weighted_frozen_jacobi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take complex Laurent polynomials with the Euler derivative and a complex-linear functional that sends the constant one to one. In each bracket subtract the functional's value from each input before forming the Laurent vector-field bracket.

On the monomials of frequencies n, minus n, and twice n, with n a nonzero integer, take the left-nested cyclic sum. Its coefficient at twice n equals four times n squared times one minus the product of the functional values on the first two monomials.

When the two functional values are conjugate and their common modulus is strictly less than one, the cyclic sum is nonzero.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/WeightedFrozenJacobi.weighted_frozen_jacobi`
