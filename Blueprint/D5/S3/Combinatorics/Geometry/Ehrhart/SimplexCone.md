# The cone over the lifted vertices

## Abstract

The cone over the lifted vertices

**Definition 1.1 (Vertices).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.Vertices`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.Vertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A d-dimensional simplex uses d plus one vertex indices.

**Definition 1.2 (Lift).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.Lift`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.Lift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A lifted vertex matrix is a square integral matrix on the vertex indices.

**Definition 1.3 (liftVertices).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.liftVertices`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.liftVertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use a leading coordinate one and place the original integer coordinates below it.

**Definition 1.4 (height).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The height is the natural floor of the sum of the half-open representatives.

**Theorem 1.5 (mulVec_zero).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.mulVec_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.mulVec_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the leading row is one, the leading output is the sum of the coefficients.

**Theorem 1.6 (cast_height).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.cast_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.cast_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With leading row one, the sum of the representatives is integral and equals the real cast of the height.

**Theorem 1.7 (height_zero).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity has height zero.

**Theorem 1.8 (height_add_neg).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height_add_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height_add_neg` (`✓ std3`). ∎

*Citation.* Akiyoshi Tsuchiya (2026). *Scott-type inequalities for trinomial h*-polynomials*. URL: <https://arxiv.org/abs/2610.35287v1>.

*Commentary.*

For a leading row of ones, the heights of an element and its inverse sum to the number of nonzero circle coordinates. Each coordinate contributes zero or one.

**Definition 1.9 (ConePoint).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.ConePoint`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.ConePoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An integral point of the cone has nonnegative coordinates under the inverse real matrix.

**Definition 1.10 (splitCone).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.splitCone`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.splitCone` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Split the coefficients into their integer floors and fractional parts. This identifies cone points with pairs consisting of a kernel element and nonnegative integral vertex multiplicities.

**Theorem 1.11 (splitCone_height).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.splitCone_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.splitCone_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The leading coordinate equals the group height plus the sum of the nonnegative integral multiplicities when the leading row is one.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.ConePoint`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.Lift`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.Vertices`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.cast_height`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height_add_neg`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.height_zero`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.liftVertices`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.mulVec_zero`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.splitCone`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.splitCone_height`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup](SimplexHeightGroup.md)
