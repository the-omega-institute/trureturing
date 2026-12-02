# Norm square classes of rational waist paths

## Abstract

For two calibrated waist lists with equal squared cosines of their total half angles, the rational edge-norm square classes agree exactly when the cosine is nonzero or the radical squares have the same class.

**Theorem 1.1 (Orthogonal rational waist projections have commensurable lengths).**

Lean statement: `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.adjacent_length_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.adjacent_length_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a rational unit waist normal, two perpendicular tangent projections have a rational scalar triple product with the normal.

Its absolute value is the product of the two positive projection lengths, so their ratio is rational.

**Theorem 1.2 (One rational square rescales the product of edge norms).**

Lean statement: `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.edge_norm_square_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.edge_norm_square_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write the tangent of each half angle as a rational coefficient times a common radical.

The real and imaginary coefficients of the angle sum obey a rational recurrence. The real coefficient rescales the edge norm product to the squared cosine of the total half angle.

**Theorem 1.3 (Equal calibrated half-angle sums with nonzero cosine give the same norm square class).**

Lean statement: `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.equal_length_norm_class`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.equal_length_norm_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each list is calibrated against one real tangent radical with rational square. The radicals may differ. Equal total half angles give the same squared cosine.

When this cosine is nonzero, both rational multipliers are nonzero and yield a common rational edge norm after rescaling.

**Theorem 1.4 (Equal squared cosines give a complete norm square-class criterion).**

Lean statement: `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.equal_squared_cosine_norm_class_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.equal_squared_cosine_norm_class_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each list is calibrated against a real tangent radical with rational square. If the squared cosines of their total half angles agree and are positive, two nonzero rational factors rescale the products of edge norms to the same value.

At zero cosine, the sine term gives a nonzero rational factor whose square times the radical square and the edge norm product is one. Thus each product of edge norms lies in its own radical-square class. The two norm classes agree precisely when the radical-square classes agree.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.adjacent_length_ratio`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.edge_norm_square_factor`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.equal_length_norm_class`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.equal_squared_cosine_norm_class_iff`
