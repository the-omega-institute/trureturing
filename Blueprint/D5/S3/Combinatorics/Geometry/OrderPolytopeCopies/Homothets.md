# Positive scaled translates of triangle-product vertices

## Abstract

Positive scaled translates of triangle-product vertices.

**Theorem 1.1 (Membership in a copy).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.mem_copy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.mem_copy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

A point belongs to the copy exactly when it is the image of one of the three-by-three-by-three chain vertex indices under the translation and positive scaling.

**Theorem 1.2 (Intersections at unequal scales).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.card_inter_copy_le_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.card_inter_copy_le_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

Two copies with different positive scales share at most one point. For two distinct shared points, the absolute difference in any coordinate in which they differ equals the scale of each copy, since every template coordinate is binary.

**Theorem 1.3 (Parameter pairs identify distinct geometric copies).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.copy_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.copy_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

The coordinatewise minimum of each copy is the translation. A common copy determines the scale because copies at unequal scales meet in at most one point, and each copy has 27 points.

**Theorem 1.4 (Unit scale).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.point_unitHomothet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.point_unitHomothet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

At scale one the image of a point is its translate.

**Theorem 1.5 (Vertices of the two-element chain).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.chainVertex_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.chainVertex_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

The vertices of the chain triangle are precisely the binary pairs whose first coordinate is at most its second coordinate.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.card_inter_copy_le_one`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.chainVertex_spec`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.copy_injective`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.mem_copy`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets.point_unitHomothet`
