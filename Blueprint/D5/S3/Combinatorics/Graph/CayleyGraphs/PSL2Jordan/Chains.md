# Universal zero Jordan chains

## Abstract

Universal zero Jordan chains

**Theorem 1.1 (Chains for the forward projective action).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.projective_chain_family`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.projective_chain_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q congruent to 3 modulo 4, there is a linear map J from the mean-zero functions to projective-pair functions such that the forward operator squared kills J and the forward operator composed with J is injective.

**Theorem 1.2 (Number of independent bottoms).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.chain_parameter_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.chain_parameter_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The affine chart has q+1 points and the mean-zero functions form a space of dimension q.

**Theorem 1.3 (Chains for the literal column operator).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_chain_family`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_chain_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transport the q-dimensional family along coordinate swap to obtain independent length-two zero chains for B_q.

**Theorem 1.4 (Rank bound for B_q).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_rank_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_rank_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q congruent to 3 modulo 4, rank(B_q) minus rank(B_q squared) is at least q.

**Theorem 1.5 (Chains for Section 2 adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_chain_family`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_chain_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every projective base pair the orbit pullback gives q independent length-two zero Jordan chains for the exact Cayley matrix.

**Theorem 1.6 (Rank bound for the Cayley matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_rank_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_rank_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q congruent to 3 modulo 4, rank(A) minus rank(A squared) is at least q.

**Theorem 1.7 (Detection at zero).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_nondiagonalizable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_nondiagonalizable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero image of a chain top belongs to the zero eigenspace and to the image of A. The eigenspaces cannot span the complex vertex-function space, since in that case its image would lie in the direct sum of the nonzero eigenspaces.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_chain_family`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_rank_gap`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_chain_family`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_nondiagonalizable`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_rank_gap`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.chain_parameter_finrank`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.projective_chain_family`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock](NilpotentBlock.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction](ProjectiveAction.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices](SourceMatrices.md)
