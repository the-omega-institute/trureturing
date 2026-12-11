# Orthogonality and distances across a cut

## Abstract

The Gram constraint for the signed nine-cube kernel

**Theorem 1.1 (The signed action is self-adjoint).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.weightedAction_self_adjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.weightedAction_self_adjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each coordinate flip reverses its own edge and preserves the edge sign. Reindexing the sum by that involution moves the weighted action from one argument of the coordinate pairing to the other.

**Theorem 1.2 (The two parts of the Gram pairing sum to zero).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.kernel_pairing_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.kernel_pairing_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed half-flip expresses a kernel word as an image when its coordinate has nonzero weight. Self-adjointness then annihilates the pairing against any other kernel word. For rooted even words, choosing the rank-four sites gives the quartet pairing from the pair and origin data.

**Theorem 1.3 (The disagreement counts have opposite residues).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.kernel_hamming_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.kernel_hamming_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over the three-element field the square of every nonzero difference is one. The Gram identity applied to the difference of the words yields the complementary Hamming counts modulo three.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.kernel_hamming_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.kernel_pairing_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram.weightedAction_self_adjoint`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang](../Q9IsotropicHuang.md)
