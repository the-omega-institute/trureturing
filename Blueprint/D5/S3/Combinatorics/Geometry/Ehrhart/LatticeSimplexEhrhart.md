# Ehrhart coefficients of a lattice simplex

## Abstract

Ehrhart coefficients of a lattice simplex

**Definition 1.1 (simplexHull).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.simplexHull`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.simplexHull` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the convex hull of the real casts of the indexed integral vertices.

**Theorem 1.2 (liftVertices_zero).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.liftVertices_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.liftVertices_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lifted vertex matrix has leading row one.

**Definition 1.3 (vertexCombination).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.vertexCombination`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.vertexCombination` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The linear map from vertex coefficients to the corresponding combination of the spatial coordinates.

**Theorem 1.4 (lift_det_ne_zero).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.lift_det_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.lift_det_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Affine independence implies that a linear dependence of the lifted vertices is zero, giving a nonzero determinant.

**Definition 1.5 (dilateEquivConeSlice).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.dilateEquivConeSlice`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.dilateEquivConeSlice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Adjoining the level coordinate identifies every dilate lattice point with a cone lattice point of that level. Nonnegative barycentric coefficients sum to the level. The zero dilate is included.

**Theorem 1.6 (hStar_simplex_coeff).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.hStar_simplex_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.hStar_simplex_coeff` (`✓ std3`). ∎

*Citation.* Victor Batyrev and Johannes Hofscheier (2013). *Lattice polytopes, finite abelian subgroups in SL(n,C) and coding theory*. URL: <https://arxiv.org/abs/1309.5312v1>.

*Commentary.*

For affine-independent vertices, coefficient j in the Ehrhart numerator is the number of elements of height j in the torus kernel of the lifted matrix. This is Proposition 2.6 for the lattice simplex.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.dilateEquivConeSlice`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.hStar_simplex_coeff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.liftVertices_zero`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.lift_det_ne_zero`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.simplexHull`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.vertexCombination`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart](LatticePolytopeEhrhart.md)
