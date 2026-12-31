# Orthostochastic rotation reconstruction

## Abstract

OrthostochasticRotationReconstruction

**Theorem 1.1 (Positive weight equations reconstruct two proper rotations).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticRotationReconstruction.weight_gates_rotation_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticRotationReconstruction.weight_gates_rotation_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The candidate weights are strictly positive, the supplied real rank-two mixed factorization and six exact normalization and orthogonality equations give literal square-root row factors. Completion by actual cross products gives two proper rotation matrices. Their entrywise product equals precisely the prescribed three rows using the preceding cofactor factorization. The full converse, two-candidate convexity bound, rank-inertia check and Walsh attachment are separate written proofs, not extra native conclusions.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticRotationReconstruction.weight_gates_rotation_product`
- Dependency: [D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants](OrthostochasticQuinticDeterminants.md)
