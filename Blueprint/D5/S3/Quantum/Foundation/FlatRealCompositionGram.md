# Gram factors of flat real-product densities

## Abstract

Real product statistics as squared norms of Gram factors.

**Theorem 1.1 (The product norm identity characterizes normalized flat Gram densities).**

Lean statement: `D5/S3/Quantum/Foundation/FlatRealCompositionGram.normalized_gram_density_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/FlatRealCompositionGram.normalized_gram_density_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G have one column per pair of computational coordinates and any finite set of rows. Apply G to the real product vector with entries uᵢvⱼ. Its squared norm equals the product of the two squared norms for all u and v exactly when the Gram matrix, divided by the number of columns, gives the flat product expectations. The normalized matrix is positive semidefinite with trace one and has the same rank as G.

**Theorem 1.2 (A flat positive semidefinite density has a norm-preserving Gram factor with exactly its rank many rows).**

Lean statement: `D5/S3/Quantum/Foundation/FlatRealCompositionGram.exists_rank_gram_of_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/FlatRealCompositionGram.exists_rank_gram_of_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Factor the density scaled by the product dimension. Express the factor's column range in an orthonormal basis to obtain exactly as many rows as the rank of the density. The Gram matrix and the norm identity on all input product vectors follow from the preserved inner products.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/FlatRealCompositionGram.exists_rank_gram_of_flat`
- Truth anchor: `D5/S3/Quantum/Foundation/FlatRealCompositionGram.normalized_gram_density_iff`
- Dependency: [D5/S3/LinearAlgebra/RealGramFeatureMap](../../LinearAlgebra/RealGramFeatureMap.md)
