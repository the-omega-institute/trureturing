# Unitary factorization by Walsh support

## Abstract

The allowed support sectors determine the unitary factors.

**Theorem 1.1 (Unitary support inclusion is equivalent to a product of sector unitaries).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.walsh_unitary_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.walsh_unitary_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the matrix be complex and square, indexed by cell words. Support inclusion together with the adjoint times the matrix equaling the identity is equivalent to the matrix, after reindexing by sector, being the block diagonal of a unique family of sector unitaries.

On each axis, a zero Walsh coordinate of the output forces a zero coordinate of the input for any allowed entry. This makes the matrix triangular by the two corresponding coordinate classes. Unitarity makes it invertible, and its inverse has the same triangular form. The inverse is also the adjoint, so the other off-diagonal block vanishes.

Applying this argument on all axes leaves precisely the sectors with identical Walsh support. Every block must be unitary, and independent unitary blocks combine to give an allowed unitary matrix.

**Theorem 1.2 (Unitary matrices in the affine image have unique Walsh factors).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.affine_unitary_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.affine_unitary_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with a matrix in the original computational coordinates. Membership in the complex affine coefficient image is equivalent to support inclusion after the existing Walsh conjugation.

The Walsh matrix is self-adjoint and its square is the identity. The conjugation therefore preserves and reflects the condition that the adjoint times the matrix is the identity. Applying the sector theorem then gives a unique family of unitary factors.

**Theorem 1.3 (Membership of the affine unitary subgroup).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.mem_affineUnitarySubgroup_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.mem_affineUnitarySubgroup_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An original-coordinate unitary matrix belongs to this subgroup exactly when its underlying matrix belongs to the complex affine coefficient image. The factorization realizes every such member by its unique sector family.

**Definition 1.4 (Group isomorphism with the product of the Walsh sector unitary groups).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.affineUnitarySectorMulEquiv`

*Formalization.* `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.affineUnitarySectorMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Assemble the sector factors as a block-diagonal matrix, undo the sector reindexing, and undo the existing Walsh conjugation. Block-diagonal multiplication and the two coordinate equivalences preserve products. The uniqueness of the sector decomposition makes this product map an isomorphism onto the affine unitary subgroup.

**Theorem 1.5 (Each active Walsh axis contributes a factor of three).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.walsh_sector_cardinality`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.walsh_sector_cardinality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each axis there is one zero index and three nonzero indices. The sector sizes are one, three on each of the three single-axis supports, nine on each of the three two-axis supports, and twenty-seven on full support.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.affineUnitarySectorMulEquiv`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.affine_unitary_factorization`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.mem_affineUnitarySubgroup_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.walsh_sector_cardinality`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors.walsh_unitary_factorization`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/ImageDimension](ImageDimension.md)
