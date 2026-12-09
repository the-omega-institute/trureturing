# Quaternion product factors

## Abstract

The coordinate matrix of real quaternion multiplication and its rectangular restrictions.

**Theorem 1.1 (Rectangular restrictions preserve the product norm).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor.factor_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor.factor_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the standard coordinates along 1, i, j and k. Restrict the two inputs to their initial coordinate subspaces of dimensions m and n, each at most four. The coefficient matrix sends the product vector to the four coordinates of the quaternion product. Its squared output norm is the product of the squared input norms, including when one dimension is zero. Zero extension preserves each input squared norm and quaternion norm squared is multiplicative.

**Theorem 1.2 (A standard right basis unit gives orthonormal output rows).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor.rightSlice_coisometry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor.rightSlice_coisometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With all four left coordinates, right multiplication by any of the four standard quaternion basis units gives a matrix whose product with its transpose is the four-dimensional identity. This gives the four-left-coordinate row Gram contribution and reduces the three-left-coordinate contribution to the removal of its last column.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor.factor_norm`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor.rightSlice_coisometry`
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
