# Injective projective contractions

## Abstract

Injective projective contractions

**Theorem 1.1 (Signed kernel in the affine chart).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.signedProjectiveKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.signedProjectiveKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cast the projective determinant character to the coefficient field. The signed kernel is cyclic, has zero sums in its third coordinate, and is alternating when χ(−1) = −1.

**Theorem 1.2 (Independence of the contracted copies).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.projective_contractPair_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.projective_contractPair_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Diagonal evaluation isolates the equality contraction. For the signed contraction at infinity, the translated character vectors have Gram entries q−1 on the diagonal and −1 otherwise. The mean-zero condition then recovers the remaining parameter.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.projective_contractPair_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.signedProjectiveKernel`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums](CharacterSums.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels](TripleKernels.md)
