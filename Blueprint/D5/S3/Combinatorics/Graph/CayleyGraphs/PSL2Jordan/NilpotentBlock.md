# The nilpotent block

## Abstract

The nilpotent block

**Theorem 1.1 (The four normalized coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_translation_pairings`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_translation_pairings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of odd characteristic with χ(−1) = −1, write q = |F| and n = q+1. Over a coefficient field K of characteristic zero, suppose a group element h acts by translation by 1 on the affine points and fixes infinity. For the shift (h,h⁻¹), the four pairings in equality and signed order are nq, nqχ(2), −nqχ(2), and −nq.

**Theorem 1.2 (Action on the two copies).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_two_copy_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_two_copy_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let F be a finite field of cardinality q with q ≡ 3 mod 4, and K a coefficient field of characteristic zero. A group G acts on the affine chart with infinity, and h acts by a ↦ a+1 on the affine chart and fixes infinity. The finset C consists of exactly the three-family connections of h. Assume the signed kernel is diagonally G-invariant and the action is transitive on diagonal triples, on ordered unequal pairs, and within each sign class of distinct triples. On the contractions of pairs of mean-zero functions the source-row action is given by the block with rows (d,dχ(2)) and (−dχ(2),−d), with d = |C|/(q−1). The cardinality counts the actual union, including in characteristic three.

**Theorem 1.3 (The explicit zero-chain construction).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_jordan_tops`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_jordan_tops` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let F be a finite field of cardinality q with q ≡ 3 mod 4, and K a coefficient field of characteristic zero. A group G acts on the affine chart with infinity, and h acts by a ↦ a+1 on the affine chart and fixes infinity. The finset C consists of exactly the three-family connections of h. Assume the signed kernel is diagonally G-invariant and the action is transitive on diagonal triples, on ordered unequal pairs, and within each sign class of distinct triples. There is a linear map J from mean-zero functions on the projective line to functions on projective pairs for which the source-row sum B satisfies B²J = 0 and BJ is injective.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_jordan_tops`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_two_copy_block`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_translation_pairings`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels](ConnectionKernels.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/ZeroJordanChains](../../../../LinearAlgebra/Matrix/ZeroJordanChains.md)
