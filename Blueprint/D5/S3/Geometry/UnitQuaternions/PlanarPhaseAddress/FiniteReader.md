# The four-digit phase table

## Abstract

The exact four-digit planar phase table.

**Theorem 1.1 (The ten unit phases).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.coordinates_distinct_and_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.coordinates_distinct_and_unit` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Prime Octant Records, optimal depth of a planar phase reader*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md>.

*Commentary.*

The ten distinct unit phases are 1, -1, i, -i, (3+4i)/5, (3-4i)/5, (-3+4i)/5, (-3-4i)/5, (-4+3i)/5, and (-4-3i)/5.

**Theorem 1.2 (Exact masses of the ten phase labels).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.table_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.table_mass` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Prime Octant Records, optimal depth of a planar phase reader*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md>.

*Commentary.*

For address digits a, b, c, d, the zero-based table row is 4a+b and the column is 4c+d. The entry is one of the ten labels. The checker sums the projective determinant area of each cell into one rational mass per label. Their numerators are 358, 288, 204, 204, 300, 300, 225, 225, 100, and 100 over the common denominator 2304.

**Theorem 1.3 (The least common denominator at depth three).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.depth_three_common_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.depth_three_common_denominator` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Prime Octant Records, optimal depth of a planar phase reader*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md>.

*Commentary.*

The least common denominator of the 64 depth-three cell areas is 141120. The cells 330, 030, 001 and 010 already force it by their reduced denominators 64, 98, 72 and 105.

**Theorem 1.4 (The denominator obstruction at smaller depths).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.fewer_digits_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.fewer_digits_impossible` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Prime Octant Records, optimal depth of a planar phase reader*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md>.

*Commentary.*

At every depth up to three, multiplying each cell area by 141120 yields an integer. The target mass 25/256 becomes 55125/4 under the same scaling, so no labeling at those depths realizes the law.

**Theorem 1.5 (Four equal areas below the central prefix).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.central_descendant_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.central_descendant_mass` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Prime Octant Records, optimal depth of a planar phase reader*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md>.

*Commentary.*

Each of the four immediate children of the three-central-digit prefix has mass 1/256. The prefix is 333 in this numbering and 000 in the source numbering with center digit zero. Three central operations give equal heights, and the next child has one quarter of the parent area.

**Theorem 1.6 (The denominator away from the central prefix).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.off_center_dyadic_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.off_center_dyadic_bound` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Prime Octant Records, optimal depth of a planar phase reader*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md>.

*Commentary.*

Each of the other 252 depth-four cells has at most seven factors of two in its reduced area denominator.

[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/zh/ch15-s05-s02-prime-octant-records.md?plain=1#L258) · [English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md?plain=1#L258)

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.central_descendant_mass`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.coordinates_distinct_and_unit`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.depth_three_common_denominator`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.fewer_digits_impossible`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.off_center_dyadic_bound`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.table_mass`
