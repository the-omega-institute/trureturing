# The shifted Huang operator on a coordinate half

## Abstract

The shifted Huang operator on a coordinate half

**Theorem 1.1 (A signed half-flip constructs a preimage).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_halfFlip_preimage`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_halfFlip_preimage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a coordinate of weight one, the half-flip anticommutator is the identity. The opposite shift signs cancel its two scalar terms, giving a preimage over any commutative ring.

**Theorem 1.2 (The two shifted operators are exact).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_image_eq_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_image_eq_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the sum of squared weights is the square of the shift, the shifted operators compose to zero. The explicit half-flip preimage proves equality of the image and kernel without division by the shift.

**Theorem 1.3 (One coordinate half detects a shifted residual).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_eq_zero_iff_coordinate_half`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_eq_zero_iff_coordinate_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the residual vanishes on the half read by the signed half-flip, the explicit preimage is zero. For the Huang eigenvalue equations in Hong, Wu and Xia, arXiv:2610.09483, Problem 2, this reduces the signed residual test to one coordinate half before reduction in any characteristic.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_eq_zero_iff_coordinate_half`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_halfFlip_preimage`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedHuangHalfResidual.shifted_image_eq_kernel`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang](../Q9IsotropicHuang.md)
