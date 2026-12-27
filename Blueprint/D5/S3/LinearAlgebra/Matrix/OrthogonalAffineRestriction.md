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

A hyperplane with nonzero normal identifies exactly when at least three coordinates of its normal are nonzero.

Agreement on the hyperplane permits only a rank-one change in the matrix. Orthogonality gives one equation for each pair of distinct columns. Three nonzero normal coordinates force the auxiliary vector in these equations to vanish. A remaining nonzero update would reflect the image and reverse orientation. When the normal has one or two nonzero coordinates, explicit updates of the identity give distinct positive-determinant completions.

**Theorem 1.4 (Classification by the affine span).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.affineSpan_identifies_iff`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.affineSpan_identifies_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonempty observation set identifies exactly when its affine span is the whole space or a hyperplane with at least three nonzero normal coordinates.

Agreement extends to the affine span. If its direction has codimension at least two, choose two orthogonal normal directions. The product of the corresponding reflections has positive determinant and fixes every point after translating the affine span to the origin. Together with the identity it gives two different admissible maps with the same observations.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.Admissible`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.Identifies`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.affineSpan_identifies_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.hyperplane_identifies_iff`
