# The four-digit phase table

## Abstract

The exact four-digit planar phase table.

**Theorem 1.1 (The ten unit phases).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.coordinates_distinct_and_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.coordinates_distinct_and_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ten distinct unit phases are 1, -1, i, -i, (3+4i)/5, (3-4i)/5, (-3+4i)/5, (-3-4i)/5, (-4+3i)/5, and (-4-3i)/5.

**Theorem 1.2 (Exact masses of the ten phase labels).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.table_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.table_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For address digits a, b, c, d, the zero-based table row is 4a+b and the column is 4c+d. The entry is one of the ten labels. The checker sums the projective determinant area of each cell into one rational mass per label. Their numerators are 358, 288, 204, 204, 300, 300, 225, 225, 100, and 100 over the common denominator 2304.

**Theorem 1.3 (The denominator obstruction at smaller depths).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.fewer_digits_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.fewer_digits_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every depth up to three, multiplying each cell area by 141120 yields an integer. The target mass 25/256 becomes 55125/4 under the same scaling, so no labeling at those depths realizes the law.

**Theorem 1.4 (Four equal areas below the central prefix).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.central_descendant_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.central_descendant_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each descendant of the three-central-digit prefix has mass 1/256. The prefix is 333 in this numbering and 000 in the source numbering with center digit zero. Three central operations give equal heights, and the next child has one quarter of the parent area.

The authoritative table and the conversion of the two numbering conventions are recorded in trureturing-books issue 6142, comment 7435802996, cited by formalization request 1594.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.central_descendant_mass`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.coordinates_distinct_and_unit`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.fewer_digits_impossible`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.table_mass`
