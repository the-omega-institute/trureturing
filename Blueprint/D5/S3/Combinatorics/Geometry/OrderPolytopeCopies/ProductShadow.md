# Weighted layers for products of triangles

## Abstract

Weighted layers for products of triangles.

**Theorem 1.1 (A lower bound from output fiber sizes).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow.weighted_layers_le_product_shadow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow.weighted_layers_le_product_shadow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

Assume the planar summand gives at least the stated planar shadow sizes for sets of at most seven points. For any finite set of pairs with a planar first component and an additive second component, the product shadow is at least the sum of the second-component layer shadow sizes weighted by consecutive increments of the planar bounds. Each contributing layer certifies enough points in the corresponding output fiber, and the certified weights sum to at most that fiber's size.

**Theorem 1.2 (The three-factor shadow bound).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow.product_shadow_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow.product_shadow_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

Assume that adding the planar summand to each planar set of at most seven points gives at least the stated planar shadow bound for that set's size. Then the shadow of the product of three copies of the summand has size at least the threshold value for every real set of at most seven translations. The layer cardinalities form nonincreasing integer partitions. Applying the weighted inequality twice and checking the partitions gives the lower bounds 0, 27, 45, 54, 72, 81, 90 and 99.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow.product_shadow_bound`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow.weighted_layers_le_product_shadow`
- Dependency: [D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow](PlanarShadow.md)
