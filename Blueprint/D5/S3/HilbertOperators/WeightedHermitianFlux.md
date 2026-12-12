# Weighted Hermitian flux

## Abstract

A Hermitian Schrödinger system has an exact weighted probability derivative controlled by the local weighted row sums.

**Theorem 1.1 (Weighted probability flux and local shell bound).**

Lean statement: `D5/S3/HilbertOperators/WeightedHermitianFlux.weighted_probability_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/WeightedHermitianFlux.weighted_probability_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite Hermitian matrix, real coordinate weights and a differentiable Schrödinger state, the derivative of the weighted squared norm equals the antisymmetrized sum of edge currents.

The absolute current is bounded by the local weighted matrix row sums times the squared coordinate norms. The row envelope can be zero away from the occupation shell where the cutoff weight varies.

This estimate applies to the finite occupation tests of the radiation quartic and underlies the time-integrated shell mass criterion.

## References

- Truth anchor: `D5/S3/HilbertOperators/WeightedHermitianFlux.weighted_probability_derivative`
