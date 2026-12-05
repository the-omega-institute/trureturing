# The Ehrhart numerator of a simplicial cone

## Abstract

The Ehrhart numerator of a simplicial cone

**Definition 1.1 (ConeSlice).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.ConeSlice`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.ConeSlice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integral cone points with leading coordinate equal to the given nonnegative integer.

**Definition 1.2 (hStar).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.hStar`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.hStar` (`✓ std3`).

*Citation.* Akiyoshi Tsuchiya (2026). *Scott-type inequalities for trinomial h*-polynomials*. URL: <https://arxiv.org/abs/2610.35287v1>.

*Commentary.*

Multiply the lattice-point generating series with integer coefficients by the power d plus one of one minus the series variable.

**Theorem 1.3 (hStar_cone_coeff).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.hStar_cone_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.hStar_cone_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an invertible lift with leading row one, coefficient j of the cone numerator counts exactly the group elements of height j. The nonzero determinant ensures the torus kernel is finite. A weak composition of the remaining height accounts for each contribution to the slice series.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.ConeSlice`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.hStar`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.hStar_cone_coeff`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone](SimplexCone.md)
