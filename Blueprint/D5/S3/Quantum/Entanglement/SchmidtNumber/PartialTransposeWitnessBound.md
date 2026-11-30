# Partial-transpose witness bounds

## Abstract

Finite-dimensional witness estimates for Schmidt-number constraints.

**Theorem 1.1 (Witness bound from a partial-transpose spectral interval).**

Lean statement: `D5/S3/Quantum/Entanglement/SchmidtNumber/PartialTransposeWitnessBound.schmidtNumberLE_partialTranspose_witness_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/SchmidtNumber/PartialTransposeWitnessBound.schmidtNumberLE_partialTranspose_witness_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yuan Gao; Gerardo Adesso (2026). *Gaussian Is All You Need: Rényi Optimizers and Optical Channel Simulation*. URL: <https://arxiv.org/abs/2611.33955v1>.

*Commentary.*

Let a bipartite state on two finite spaces of equal dimension have Schmidt number at most r. If the partial transpose of a witness lies between aI and bI in Loewner order, its expectation in the state is at most b + (b − a)(r − 1)/2. The proof factors the partial transpose of a pure projector by the swap permutation, bounds its negative spectral mass by the Schmidt rank, then takes a convex average.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/SchmidtNumber/PartialTransposeWitnessBound.schmidtNumberLE_partialTranspose_witness_bound`
- Dependency: [D5/S3/Quantum/Classicalization/XuImaiGuhneSimultaneousUnboundedness](../../Classicalization/XuImaiGuhneSimultaneousUnboundedness.md)
- Dependency: [D5/S3/Quantum/Entanglement/PermutationCriteria/BellBlocks](../PermutationCriteria/BellBlocks.md)
- Dependency: [D5/S3/Quantum/Entanglement/TavakoliMorelliIncompleteEAM](../TavakoliMorelliIncompleteEAM.md)
- Dependency: [D5/S3/Quantum/Matrix/PartialTransposeTrace](../../Matrix/PartialTransposeTrace.md)
