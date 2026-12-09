# Mod-two shuffle products of simplicial chains

## Abstract

The mod-two shuffle product of simplicial chains satisfies the boundary, additivity, naturality and vertex identities.

**Definition 1.1 (Chains with coefficients in the field of two elements).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.SimpChain`

*Formalization.* `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.SimpChain` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A degree-n chain is a homomorphism from the coefficient module into degree n of the simplicial chain complex.

**Definition 1.2 (Shuffle product along a simplicial map).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffleProduct`

*Formalization.* `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffleProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a simplicial map from the product of two simplicial sets to a third, the shuffle product sends a pair of chains to a chain in the target of degree the sum of their degrees.

**Theorem 1.3 (Boundary in positive degrees).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When both input degrees are positive, the boundary is the sum of the products obtained by taking the boundary of one input at a time.

**Theorem 1.4 (Boundary with right degree zero).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary_left`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the left degree is positive and the right degree is zero, the boundary is the product of the left boundary and the original right chain.

**Theorem 1.5 (Boundary with left degree zero).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary_right`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the right degree is positive and the left degree is zero, the boundary is the product of the original left chain and the right boundary.

**Theorem 1.6 (Additivity in the left chain).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_add_left`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_add_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed map and right chain, the product of a sum of left chains is the sum of the two products.

**Theorem 1.7 (Additivity in the right chain).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_add_right`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_add_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed map and left chain, the product of a sum of right chains is the sum of the two products.

**Theorem 1.8 (Naturality for commuting endomorphisms).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_natural`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the product map intertwines the product of two input endomorphisms with a target endomorphism. Applying the induced chain maps before the shuffle product gives the same chain as applying the target chain map afterward.

**Theorem 1.9 (Product of vertex generators).**

Lean statement: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_vertex`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the two degree-zero generators is the generator of the image of the pair of vertices.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.SimpChain`
- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffleProduct`
- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_add_left`
- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_add_right`
- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary`
- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary_left`
- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_boundary_right`
- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_natural`
- Truth anchor: `D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.shuffle_product_vertex`
- Dependency: [D5/S3/HomologicalAlgebra/EilenbergZilber/Bisimplicial](Bisimplicial.md)
