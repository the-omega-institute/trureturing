# Recovering bond algebra multiplication from cyclic traces

## Abstract

Recovering bond algebra multiplication from cyclic traces

**Theorem 1.1 (Equal block tensors determine linear equivalences).**

Lean statement: `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity.block_equivs`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity.block_equivs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the products in each block span the bond algebra. Equality of the full cyclic trace tensors identifies the kernels of the block maps through the nondegenerate trace pairing. This gives linear equivalences on both block images.

**Theorem 1.2 (The repeated block recovers multiplication).**

Lean statement: `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity.block_multiplication_rigidity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity.block_multiplication_rigidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two equally long blocks have the same linear equivalence. Preservation of their triple trace pairing forces its image of the identity to be central and the map to be a nonzero scalar times an algebra equivalence.

## References

- Truth anchor: `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity.block_equivs`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity.block_multiplication_rigidity`
- Dependency: [D5/S3/Quantum/TensorNetworks/PeriodicMPSParentIntersection](../../PeriodicMPSParentIntersection.md)
