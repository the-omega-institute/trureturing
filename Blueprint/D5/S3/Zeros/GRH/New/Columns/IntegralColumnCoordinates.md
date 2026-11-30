# Integral coordinates for stage-zero columns

## Abstract

Integral coordinates for stage-zero columns

**Definition 1.1 (Evaluation at integral class representatives).**

Lean statement: `D5/S3/Zeros/GRH/New/Columns/IntegralColumnCoordinates.integralColumnCoordinates`

*Formalization.* `D5/S3/Zeros/GRH/New/Columns/IntegralColumnCoordinates.integralColumnCoordinates` (`✓ std3`).

*Citation.* Levent Alpöge with Claude (2026). *The Generalized Riemann Hypothesis for Dirichlet L-functions, in Lean 4 (compact edition)*. URL: <https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md>.

*Commentary.*

Let K be D.columnLevel 0, C the set of double cosets StdClasses K, I the Weyl indices of X₀ at weight κ, and O the valuation ring of the fixed p-adic embedding. For any p-integral system of representatives ρ of C, evaluation at ρ gives an O-linear equivalence from D.integralColumns to the functions C → I → O. The gauge test at each representative gives the forward map. The inverse includes the coordinates in ℂ and applies complex free-level interpolation. Every adelic point is a rational translate of a representative followed by right multiplication by an element of K. Equivariance and gauge invariance under these two operations carry the bound from the representative to that point.

The forward coordinates, included in ℂ, are the Weyl coordinates of the original form at ρ. The interpolated form evaluates at ρ to the input coordinates. The product |C| · |I| is both the O-finrank of the integral lattice and the complex dimension of D.Column.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Columns/IntegralColumnCoordinates.integralColumnCoordinates`
- Dependency: [D5/S3/Zeros/GRH/Lib/Adelic/CuspForms/ClassReps](../../Lib/Adelic/CuspForms/ClassReps.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/Adelic/CuspForms/DeltaForms](../../Lib/Adelic/CuspForms/DeltaForms.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/Adelic/Transference/MassBasic](../../Lib/Adelic/Transference/MassBasic.md)
- Dependency: [D5/S3/Zeros/GRH/New/Curve/LiveSum](../Curve/LiveSum.md)
- Dependency: [D5/S3/Zeros/GRH/New/Exchange/CrudeModularData](../Exchange/CrudeModularData.md)
