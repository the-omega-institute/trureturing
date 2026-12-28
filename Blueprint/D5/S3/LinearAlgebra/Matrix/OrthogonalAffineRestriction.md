# Identifying affine maps with orthogonal columns

## Abstract

A normal-support criterion for identifying a positively oriented affine map from a hyperplane, and its extension to affine spans.

**Definition 1.1 (Affine maps in the class).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.Admissible`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.Admissible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In a finite coordinate space over a linearly ordered field, the linear matrix has positive determinant and its columns are pairwise orthogonal for the coordinate dot product. The offset is arbitrary.

**Definition 1.2 (Identification by a set).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.Identifies`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.Identifies` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A set identifies the map when two admissible maps which agree at every point of the set have equal matrices and offsets.

**Theorem 1.3 (The normal-support threshold).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.hyperplane_identifies_iff`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.hyperplane_identifies_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A hyperplane with nonzero normal identifies exactly when at least three coordinates of its normal are nonzero. The zero normal at level zero gives the whole space, which identifies with support zero.

Agreement on the hyperplane permits only a rank-one change in the matrix. Orthogonality gives one equation for each pair of distinct columns. Three nonzero normal coordinates force the auxiliary vector in these equations to vanish. A remaining nonzero update would reflect the image and reverse orientation. When the normal has one or two nonzero coordinates, compare the identity with the map x ↦ x + (n·x − c)w. At support one, take the supported entry of w to be the reciprocal of the corresponding entry of n. At support two, write the supported entries of n as a and b and take those of w to be −2a/(4a²+b²) and b/(4a²+b²). In both cases all other entries of w are zero, the columns remain orthogonal, and the determinant is positive.

**Theorem 1.4 (Classification by the affine span).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.affineSpan_identifies_iff`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.affineSpan_identifies_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonempty observation set identifies exactly when its affine span is the whole space or a hyperplane with at least three nonzero normal coordinates. In real three-dimensional space, three noncollinear points identify exactly when each coordinate direction is transverse to their plane. In dimension zero, empty observations identify the unique admissible map. Their affine span is empty, so the stated equivalence requires a nonempty observation set.

Agreement extends to the affine span. If its direction has codimension at least two, choose two orthogonal normal directions. The product of the corresponding reflections has positive determinant and fixes every point after translating the affine span to the origin. Together with the identity it gives two different admissible maps with the same observations.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.Admissible`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.Identifies`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.affineSpan_identifies_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.hyperplane_identifies_iff`
