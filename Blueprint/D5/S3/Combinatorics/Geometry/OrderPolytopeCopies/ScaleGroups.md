# Grouping real copies by scale

## Abstract

Grouping real copies by scale.

**Theorem 1.1 (Containment of a union of copies).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.copyUnion_subset_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.copyUnion_subset_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

A real host contains the union of a family exactly when it contains each member copy.

**Theorem 1.2 (Cancellation of a common positive scale).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.equal_scale_normalization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.equal_scale_normalization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

For a finite family at a common positive scale, dividing real translations by that scale produces as many distinct translations as there are copies. The sum of the translation set with the template vertex set has the same cardinality as the original union.

**Theorem 1.3 (All fitting parameter pairs).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.mem_fittingCopies`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.mem_fittingCopies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

A parameter pair is counted exactly when its copy lies in the host. The family is finite since a copy's translation and the image of a fixed nonzero template vertex are an ordered pair of host points and determine both parameters.

**Theorem 1.4 (Loss from intersecting scale groups).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.cross_scale_union_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.cross_scale_union_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

For two families with unequal scales across the two groups, the sum of their union sizes exceeds the total union size by at most the product of the family sizes.

**Theorem 1.5 (From one scale to arbitrary scales).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.threshold_of_single_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.threshold_of_single_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

Assume that each set of at most seven real translations satisfies the one-scale bound. Any family of at most seven distinct positive parameter pairs then has a union of at least the threshold size. Separate one scale, use the cross-scale intersection bound, and induct on the remaining family. The threshold values satisfy the resulting binary split inequalities.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.copyUnion_subset_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.cross_scale_union_bound`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.equal_scale_normalization`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.mem_fittingCopies`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups.threshold_of_single_scale`
- Dependency: [D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExplicitHosts](ExplicitHosts.md)
