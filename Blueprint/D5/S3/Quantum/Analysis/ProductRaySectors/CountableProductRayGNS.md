# GNS sectors of countable qubit product rays

## Abstract

Squared Fubini–Study angles classify the canonical qubit product-ray GNS pair.

**Theorem 1.1 (Equivalence and disjointness).**

Lean statement: `D5/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS.product_ray_gns_dichotomy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS.product_ray_gns_dichotomy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Represent each ray by a unit qubit and compute the sitewise overlap moduli. Changing either representative by a unit phase preserves every modulus. The moduli define the canonical pair of product state functionals on the same qubit algebra.

Their GNS representations are unitarily equivalent exactly when the squared local Fubini–Study angles are summable, and disjoint exactly when that series diverges. This is the canonical pair GNS dichotomy expressed through the positive-tail criterion.

**Theorem 1.2 (Equivalence from a positive tail).**

Lean statement: `D5/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS.product_ray_gnsEquivalent_iff_exists_tailProduct_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS.product_ray_gnsEquivalent_iff_exists_tailProduct_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical pair is GNS equivalent exactly when some overlap tail has positive limit. A zero overlap at one site can kill the product beginning at zero, while the tail beginning after that site can still have positive limit.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS.product_ray_gnsEquivalent_iff_exists_tailProduct_pos`
- Truth anchor: `D5/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS.product_ray_gns_dichotomy`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/PureGNSExtensionSectors](../NullConeGravity/PureGNSExtensionSectors.md)
- Dependency: [D5/S3/QuantumBounds/CountableRayTailProducts](../../../QuantumBounds/CountableRayTailProducts.md)
