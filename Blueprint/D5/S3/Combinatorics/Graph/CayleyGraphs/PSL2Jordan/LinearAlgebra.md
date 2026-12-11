# Rank drop and transport

## Abstract

Rank drop and transport

**Theorem 1.1 (The square-zero block).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.jordan_tops_of_two_copy_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.jordan_tops_of_two_copy_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B be an endomorphism of a vector space over K and let j inject two copies of a vector space W into it. If B acts on the image of j by the block with rows (d,dε) and (−dε,−d), with d ≠ 0 and ε² = 1, then J from the first copy has B²J = 0 and BJ injective.

**Theorem 1.2 (Rank drop from chain bottoms).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.finrank_add_matrix_rank_sq_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.finrank_add_matrix_rank_sq_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a square matrix A over a field with a finite index type, let J be a linear map from a parameter space into the space of column vectors on that index type. If A²J = 0 and AJ is injective, the rank of A is at least the rank of A² plus the dimension of the parameter space. The bottoms lie in the kernel of the restriction to the image.

**Theorem 1.3 (Transport of zero chains).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.zero_chain_family_through_injective_intertwiner`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.zero_chain_family_through_injective_intertwiner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For endomorphisms T and S of vector spaces over the same field, let L be a linear injection with SL = LT. If T²J = 0 and TJ is injective, then S²(LJ) = 0 and S(LJ) is injective.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.finrank_add_matrix_rank_sq_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.jordan_tops_of_two_copy_block`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.zero_chain_family_through_injective_intertwiner`
