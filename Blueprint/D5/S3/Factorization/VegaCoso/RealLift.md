# Augmentation in the symmetric polynomial coordinate

## Abstract

The augmentation of a symmetric integral Laurent sum is evaluation at two in its ordinary polynomial coordinate.

**Theorem 1.1 (Augmentation in the symmetric polynomial coordinate).**

$$\forall p: \mathbb{Z}[Y], \operatorname{laurentAugmentation}(\operatorname{symmetricEval}(p)) = \operatorname{eval}(p, 2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/RealLift.augmentation_symmetricEval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two Laurent monomials X and X⁻¹ both augment to 1, so their sum augments to 2.

## References

- Truth anchor: `D5/S3/Factorization/VegaCoso/RealLift.augmentation_symmetricEval`
- Dependency: [D5/S3/Factorization/VegaCoso/Prime](Prime.md)
- Dependency: [D5/S3/Factorization/VegaCoso/Support](Support.md)
