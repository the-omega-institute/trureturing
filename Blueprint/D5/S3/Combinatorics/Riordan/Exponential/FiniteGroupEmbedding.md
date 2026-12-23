# Finite group embeddings by complex characters

## Abstract

The generator bound for finite groups represented in products of complex units.

**Theorem 1.1 (A faithful family of complex characters).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/FiniteGroupEmbedding.exists_embedding_of_rank_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Riordan/Exponential/FiniteGroupEmbedding.exists_embedding_of_rank_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex character group has the same rank as the finite abelian source. Choose generators of the character group and evaluate them to separate the source elements, filling any unused coordinates with trivial characters.

**Theorem 1.2 (The generator bound from coordinate projections).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/FiniteGroupEmbedding.rank_le_of_embedding`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Riordan/Exponential/FiniteGroupEmbedding.rank_le_of_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each coordinate image in the complex units is finite and cyclic. Induct on the number of coordinates, using the remaining coordinates on the kernel of the first projection. Lifting a generator of the image and adjoining generators of the kernel gives the rank bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/FiniteGroupEmbedding.exists_embedding_of_rank_le`
- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/FiniteGroupEmbedding.rank_le_of_embedding`
