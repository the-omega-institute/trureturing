# Completing a packing by orbits

## Abstract

Unique completion of large linear packings under a free involution.

**Theorem 1.1 (An invariant extension unique among all full extensions).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionCompletion.free_involution_completion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionCompletion.free_involution_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On 112 points, take a linear family of 104 to 112 eleven-sets preserved by a fixed-point-free involution. Any two full extensions share at least 104 blocks, so rigidity forces equality even without symmetry. Below 112 blocks the pair lemma gives two new disjoint blocks exchanged by the involution. At 111 blocks each would separately complete the packing, contradicting uniqueness. Otherwise insert both and induct on the deficit.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionCompletion.free_involution_completion`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionRigidity](CompletionRigidity.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen](ReplicationTen.md)
