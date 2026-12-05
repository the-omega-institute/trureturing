# Lattice polytopes and the degree-one coefficient

## Abstract

Lattice polytopes and the degree-one coefficient

**Definition 1.1 (ZPoint).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.ZPoint`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.ZPoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integral points in dimension d are vectors of d integers.

**Definition 1.2 (RPoint).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.RPoint`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.RPoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Real points in dimension d are vectors of d reals.

**Definition 1.3 (LatticePolytope).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.LatticePolytope`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.LatticePolytope` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite family of integral generators spans the real vector space affinely in the coordinates of its affine lattice.

**Definition 1.4 (LatticePolytope.carrier).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.carrier`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.carrier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The underlying real set is the convex hull of the integral generators after casting.

**Definition 1.5 (DilatePoints).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.DilatePoints`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.DilatePoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the integral points whose real casts belong to the indicated nonnegative dilate.

**Definition 1.6 (ehrhart).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.ehrhart`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.ehrhart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count integral points in each nonnegative dilate.

**Theorem 1.7 (simplex_of_hStar_one_zero).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.simplex_of_hStar_one_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.simplex_of_hStar_one_zero` (`✓ std3`). ∎

*Citation.* Akiyoshi Tsuchiya (2026). *Scott-type inequalities for trinomial h*-polynomials*. URL: <https://arxiv.org/abs/2610.35287v1>.

*Commentary.*

The first numerator coefficient is the number of lattice points minus (d + 1). A spanning affine-independent subset already contains d plus one points. When the coefficient vanishes, the integral points in the polytope are exactly the range of the chosen vertices, which have the original convex hull. Conversely, when such vertices exhaust the integral points, their affine independence gives exactly d plus one points and the coefficient vanishes.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.DilatePoints`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.LatticePolytope`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.RPoint`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.ZPoint`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.carrier`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.ehrhart`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.simplex_of_hStar_one_zero`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries](SimplexEhrhartSeries.md)
