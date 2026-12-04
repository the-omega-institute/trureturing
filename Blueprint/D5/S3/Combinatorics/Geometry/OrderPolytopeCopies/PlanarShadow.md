# Planar triangle shadows over the reals

## Abstract

Planar triangle shadows over the reals.

**Theorem 1.1 (Fiber membership).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.mem_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.mem_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

A first coordinate belongs to the fiber over a second coordinate exactly when the ordered pair belongs to the set.

**Theorem 1.2 (Counting by fibers).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.card_eq_sum_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.card_eq_sum_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

If the second coordinates lie in a finite set, the sum of the fiber sizes over that set counts every pair once.

**Theorem 1.3 (Membership in a size layer).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.mem_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.mem_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

A second coordinate lies in layer i exactly when its fiber has at least i plus one points.

**Theorem 1.4 (Layers are nested).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.rows_antitone`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.rows_antitone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

The sets of second coordinates decrease as the required size increases.

**Theorem 1.5 (Counting by nested layers).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.card_eq_sum_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.card_eq_sum_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Site Mou (2026). *Homothetic Copies of Polytopes and Binomial Barcodes*. DOI: [10.48550/arXiv.2611.32429](https://doi.org/10.48550/arXiv.2611.32429). URL: <https://arxiv.org/abs/2611.32429v3>.

*Commentary.*

If k is at least the cardinality of the finite set of pairs, the sum of its first k layer sizes equals its size.

**Theorem 1.6 (A triangular bound on the surplus).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.plane_shadow_surplus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.plane_shadow_surplus` (`✓ std3`). ∎

*Citation.* Bernardo M. Ábrego, Silvia Fernández-Merchant, and Bernardo Llano (2010). *On the Maximum Number of Translates in a Point Set*. DOI: [10.1007/s00454-008-9111-9](https://doi.org/10.1007/s00454-008-9111-9).

*Commentary.*

For any finite real planar point set A, let s be the gain in size after adding the three-point unit coordinate triangle. The size of A is at most the binomial coefficient choosing two from s. The bound is the inverse form of Theorem 1 for rational dimension two. Each point of A gives a distinct translate of the unit triangle inside the sumset. Conversely, a host containing a given number of translates contains the sumset of their shifts with the triangle. The Lean proof works directly with finite real fibers. In a nonempty row the unit shift contributes one new point beyond its previous size. The resulting layer inequalities bound the size of layer i by the nonnegative part of s minus the quantity i plus one. Summing gives the triangular bound.

**Theorem 1.7 (Small planar shadows).**

Lean statement: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.planarCount_le_plane_shadow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.planarCount_le_plane_shadow` (`✓ std3`). ∎

*Citation.* Bernardo M. Ábrego, Silvia Fernández-Merchant, and Bernardo Llano (2010). *On the Maximum Number of Translates in a Point Set*. DOI: [10.1007/s00454-008-9111-9](https://doi.org/10.1007/s00454-008-9111-9).

*Commentary.*

Inverting the fixed-translate formula of Theorem 1 for rational dimension two gives, for up to seven points, the lower bounds 0, 3, 5, 6, 8, 9, 10 and 12 for the size of the shadow, including the empty case.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.card_eq_sum_fiber`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.card_eq_sum_rows`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.mem_fiber`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.mem_rows`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.planarCount_le_plane_shadow`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.plane_shadow_surplus`
- Truth anchor: `D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow.rows_antitone`
- Dependency: [D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups](ScaleGroups.md)
