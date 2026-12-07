# The odd material transport identity

## Abstract

The reduced curl equation has an exact square factor after substitution of the material readings.

**Theorem 1.1 (Cancel the square of the spatial symbol).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/OddMaterialTransport.odd_material_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/OddMaterialTransport.odd_material_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a spatial covector and encode the coefficient derivatives at an epoch by real scalar jets. The two diagonal metric weights have logarithmic derivatives given by minus twice their directional expansion rates. The observation coefficient is normalized using the difference of those rates, and the shift coefficient obeys its first derivative relation.

The first derivative of the product of the observation coefficient and the first symbol derivative equals the spatial symbol times a wave-vector-independent coefficient. Differentiating once more gives the product-rule expression for its second derivative. The vorticity remainder factors as the symbol squared times the product of the two expansion rates and the stated scalar coefficients.

Together these identities make the full reduced curl residual equal the symbol squared times the primitive third-order strain residual, including the vorticity term. The statement checks the scalar jet algebra used in the marked LRS transport calculation.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/OddMaterialTransport.odd_material_transport`
