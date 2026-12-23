# Lower thresholds for arbitrary real hosts

## Abstract

Lower thresholds for arbitrary real hosts.

**Theorem 1.1 (The product vertex set).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds.vertices_eq_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds.vertices_eq_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

The template is exactly the Cartesian product of the three chain triangles, with each pair in its own planar factor.

**Theorem 1.2 (Necessary host size).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds.threshold_le_host`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds.threshold_le_host` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

If a finite real host contains at least m fitting parameter pairs for m at most seven, its cardinality is at least the m-th threshold. Choose m distinct pairs. In a single scale group the pairwise shear sends the chain triangle to the unit coordinate triangle and the product shadow bound applies. The scale-group inequality extends this bound to arbitrary positive scales.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds.threshold_le_host`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds.vertices_eq_product`
- Dependency: [D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow](ProductShadow.md)
