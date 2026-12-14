# Coordinate factorization of the continued Cauchy kernel

## Abstract

Coordinate factorization of the continued Cauchy kernel.

**Theorem 1.1 (The scalar operator is the continued Cauchy integral).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ProductAction.continuedCauchyScalarOp_ae`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ProductAction.continuedCauchyScalarOp_ae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar operator integrates the exact signed kernel on the open interval with restricted Lebesgue measure. Its square-integrable kernel is the degree-one instance of the cube kernel under the measure-preserving evaluation map.

**Theorem 1.2 (All coordinate actions give the exact Cauchy product operator).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ProductAction.continuedCauchyProductOp_eq_actOn`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ProductAction.continuedCauchyProductOp_eq_actOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a simple product input, Fubini factors its product-kernel integral into the product of the scalar Cauchy integrals. Density identifies the two bounded operators on the entire cube. The parameter ranges over the closed interval from minus N to N, including both endpoints.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ProductAction.continuedCauchyProductOp_eq_actOn`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ProductAction.continuedCauchyScalarOp_ae`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction](CoordinateAction.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/Exterior](Exterior.md)
