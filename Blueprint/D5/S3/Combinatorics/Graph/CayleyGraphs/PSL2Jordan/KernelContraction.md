# Injective projective contractions

## Abstract

Injective projective contractions

**Definition 1.1 (Signed kernel in the affine chart).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.signedProjectiveKernel`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.signedProjectiveKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite field F and a coefficient field K, cast the integer-valued projective determinant character to K. The resulting kernel is cyclic, its third-coordinate sums vanish in odd characteristic of F, and swapping the first two coordinates negates it when χ(−1) = −1.

**Theorem 1.2 (Independence of the contracted copies).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.projective_contractPair_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.projective_contractPair_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of odd characteristic and a coefficient field K of characteristic zero, contraction against the equality and signed kernels is injective on pairs of mean-zero functions on the projective line. Diagonal evaluation isolates the equality contraction. At infinity, the full quadratic-character correlation gives the Gram entries of the signed translates, q−1 on the diagonal and −1 otherwise, where q = |F|.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.projective_contractPair_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.signedProjectiveKernel`
- Dependency: [D5/S3/Arith/CharacterSums/QuadraticCharacterGram](../../../../Arith/CharacterSums/QuadraticCharacterGram.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums](CharacterSums.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels](TripleKernels.md)
