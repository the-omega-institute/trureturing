# Exact Bloch kernel plane and frame-free Gram moments

## Abstract

Exact Bloch kernel plane and frame-free Gram moments

**Theorem 1.1 (Rank two is equivalent to perpendicular kernel lines).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.cross_rank_two_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.cross_rank_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the literal rectangular cross matrix, transposition transports its kernel isomorphically to the first kernel intersected with the annihilator of the second. The rank-two criterion follows with no common eigenframe hypothesis.

**Theorem 1.2 (The common kernel plane supplies independently injective factors).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.actual_kernel_plane_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.actual_kernel_plane_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An orthonormal input frame is constructed from the common annihilator plane. The two discarded kernel directions cancel on different sides of the original cross product, and the two image factors remain independently injective.

**Theorem 1.3 (The Gram trace and product are independent of the frame).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.cross_gram_projector_invariants`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.cross_gram_projector_invariants` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact first trace equals the uncompressed Gram trace. The second singular-value invariant is the product of the compressed Gram determinants, each computed by trace identities on the same projector without choosing a frame for evaluation.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.actual_kernel_plane_factor`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.cross_gram_projector_invariants`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BlochKernelPlane.cross_rank_two_iff`
