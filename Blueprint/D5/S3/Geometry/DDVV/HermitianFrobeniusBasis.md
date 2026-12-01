# The whole Hermitian Frobenius space

## Abstract

The whole Hermitian Frobenius space

**Definition 1.1 (Entrywise real inner product).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.MatSpace`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.MatSpace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

MatSpace A K is the twice nested L2 product over the matrix index A with entries in the scalar type K.

**Definition 1.2 (Pack an ordinary matrix).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.pack`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.pack` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

pack sends a square matrix to its two nested L2 products, preserving each entry.

**Definition 1.3 (Read an ordinary matrix).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

unpack reads the entries of a vector in MatSpace as an ordinary square matrix.

**Definition 1.4 (Hermitian subspace).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.hermitian`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.hermitian` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite linearly ordered matrix index type and a normed real division algebra with star linear over the reals, hermitian is the real submodule of MatSpace whose unpacked matrices equal their conjugate transposes.

**Definition 1.5 (Full orthonormal basis).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.basis`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.basis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a real orthonormal scalar basis b of a normed real division algebra with real-linear, norm-preserving star and with each star-fixed scalar a real multiple of one, basis b constructs a real orthonormal basis for the entire Hermitian subspace, indexed by UnitIndex. The scalar inner product is induced by the norm via the parallelogram law. Each distinct upper pair has disjoint support, star preserves the real inner product and the square-root factor normalizes its two entries. To span, expand each upper entry in b with coefficients multiplied by the square root of two, and each diagonal entry as a real multiple of one. Lower entries then follow by self-adjointness.

**Theorem 1.6 (Explicit matrix coordinates).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack_basis`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every scalar orthonormal basis b satisfying the real-diagonal hypothesis and every unit index u, unpack of basis b u is matrixUnit b u.

**Definition 1.7 (Real bilinear commutator).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.commutator`

*Formalization.* `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.commutator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bilinear map on two vectors in the Hermitian subspace packs the product of their ordinary matrices minus the reverse product into MatSpace.

**Theorem 1.8 (Commutator norm bridge).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.commutator_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.commutator_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two vectors in the Hermitian subspace, the norm of commutator equals the raw Frobenius norm of the ordinary matrix commutator.

**Theorem 1.9 (Input norm bridge).**

Lean statement: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any vector in the Hermitian subspace, its inner product space norm equals the ordinary scoped Frobenius norm of its unpacked matrix.

## References

- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.MatSpace`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.basis`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.commutator`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.commutator_norm`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.hermitian`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.pack`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack_basis`
- Truth anchor: `D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.unpack_norm`
- Dependency: [D5/S3/Geometry/DDVV/HermitianCommutatorCount](HermitianCommutatorCount.md)
