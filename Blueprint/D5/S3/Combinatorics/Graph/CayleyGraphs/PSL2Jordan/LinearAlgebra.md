# Rank drop and transport

## Abstract

Rank drop and transport

**Theorem 1.1 (The square-zero block).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.jordan_tops_of_two_copy_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.jordan_tops_of_two_copy_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The block with rows (d, dε) and (−dε, −d) has square zero when ε² = 1. If d is nonzero, its restriction to the first copy is injective, so each basis of that copy gives independent zero Jordan chains.

**Theorem 1.2 (Rank drop from chain bottoms).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.finrank_add_matrix_rank_sq_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.finrank_add_matrix_rank_sq_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The chain bottoms lie in the image of the matrix and in its kernel. Rank-nullity on the restriction to the image gives the rank of the square plus the dimension of the chain parameter space as a lower bound on the rank.

**Theorem 1.3 (Transport of zero chains).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.zero_chain_family_through_injective_intertwiner`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.zero_chain_family_through_injective_intertwiner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A linear injection intertwining two operators sends chain tops to chain tops and preserves independence of their images.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.finrank_add_matrix_rank_sq_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.jordan_tops_of_two_copy_block`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.zero_chain_family_through_injective_intertwiner`
