# Affine Fit Failures in Triple Designs

## Abstract

A global failure of scalar affine fitting yields a lower bound on the number of failing indexed blocks. The bound is sharp for balanced triples in four-element blocks.

**Definition 1.1 (Affine fit).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.Fits`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.Fits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two columns have field-valued entries on the same rows. A fit is a single slope and intercept on the specified subset. The slope may be zero and first coordinates may repeat.

**Definition 1.2 (Indexed block incidences).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.incidence`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.incidence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count each block index whose block contains the specified subset. Distinct indices may have equal blocks.

**Definition 1.3 (Failing blocks).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failures`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failures` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each block is tested using its own slope and intercept. Count an index if there is no fit on its block.

**Theorem 1.4 (Lower bound from triple coverage).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failure_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failure_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With at least three rows and no full-table fit, choose three nonempty row classes for which every transversal triple fails. If two rows with equal first coordinate have different second coordinates, use those two singleton classes and the remaining rows. Otherwise, choose two points with different first coordinates and the line through them. Use all rows at the first point, all other rows on the line, and the rows off the line.

For at least three rows, the product of the class sizes is at least the total size minus two. Each transversal belongs to at least as many indexed blocks as the given triple multiplicity. Any block containing such a triple fails, so the size cap is needed on failing blocks only. Each of those blocks contains at most two transversal triples. Coverage is needed on failing triples only. Counting the incidences in both orders gives the bound. The bound is zero for fewer than three rows.

**Theorem 1.5 (Attainment under exact balance at the marked pair).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failure_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failure_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose two distinct rows and assign them first coordinate zero and unequal second coordinates zero and one. Give all others first coordinate one and second coordinate zero. An indexed block fails precisely when it contains both chosen rows. The slope and intercept can fit the remaining data of any other block.

Count incidences of triples formed from the distinguished pair and a third distinct row. Exact triple coverage and block size four are needed only for triples and blocks containing the distinguished pair. This gives exactly twice as many incidences as failing blocks. The construction uses only zero and one as column values and works over every field.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.Fits`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failure_attainment`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failure_bound`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.failures`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.incidence`
- Dependency: [D5/S3/Geometry/FiniteGeometry/AffinePlaneLines](AffinePlaneLines.md)
