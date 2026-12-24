# Gram factors of flat real-product densities

## Abstract

Real product statistics as squared norms of Gram factors.

**Theorem 1.1 (The product norm identity characterizes normalized flat Gram densities).**

Lean statement: `D5/S3/Quantum/Foundation/FlatRealCompositionGram.normalized_gram_density_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/FlatRealCompositionGram.normalized_gram_density_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let both computational coordinate sets be finite and nonempty. Let G have one column per coordinate pair and any finite set of rows. Apply G to the real product vector with entries uᵢvⱼ. Its squared norm equals the product of the two squared norms for all u and v exactly when the Gram matrix divided by the number of columns is positive semidefinite, has trace one and the same rank as G, and gives the normalized flat product expectations.

**Theorem 1.2 (A flat positive semidefinite density has a norm-preserving Gram factor with exactly its rank many rows).**

Lean statement: `D5/S3/Quantum/Foundation/FlatRealCompositionGram.exists_rank_gram_of_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/FlatRealCompositionGram.exists_rank_gram_of_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a positive semidefinite matrix with the normalized flat product expectations on two nonempty finite factors. Factor the matrix scaled by the product dimension. Express the factor's column range in an orthonormal basis to obtain exactly as many rows as the rank of the matrix. The preserved inner products give the scaled Gram matrix and the unnormalized product norm identity on every input product vector.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/FlatRealCompositionGram.exists_rank_gram_of_flat`
- Truth anchor: `D5/S3/Quantum/Foundation/FlatRealCompositionGram.normalized_gram_density_iff`
- Dependency: [D5/S3/LinearAlgebra/RealGramFeatureMap](../../LinearAlgebra/RealGramFeatureMap.md)
