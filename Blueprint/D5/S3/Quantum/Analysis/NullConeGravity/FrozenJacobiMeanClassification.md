# Frozen Laurent means preserving Jacobi

## Abstract

Evaluation at a nonzero complex point is the precise condition for a normalized frozen Laurent mean to preserve Jacobi.

**Theorem 1.1 (The isolated Laurent coefficient and the evaluation criterion).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/FrozenJacobiMeanClassification.frozen_jacobi_mean_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/FrozenJacobiMeanClassification.frozen_jacobi_mean_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take complex Laurent polynomials with the Euler derivative, and a complex-linear functional that sends the constant one to one. In each bracket remove the functional value from each input before taking the Laurent vector-field bracket.

For input monomials of integer frequencies i, j and k, with k distinct from i and j, the coefficient of the left-nested cyclic sum at k is the negative of the product of k, the difference j minus i, and the difference between the moment at i plus j and the product of the moments at i and j.

The frozen cyclic sum vanishes for all Laurent inputs exactly when the functional is multiplicative. Equivalently there is a nonzero complex value at which evaluating every Laurent polynomial gives the functional.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/FrozenJacobiMeanClassification.frozen_jacobi_mean_classification`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/WeightedFrozenJacobi](WeightedFrozenJacobi.md)
