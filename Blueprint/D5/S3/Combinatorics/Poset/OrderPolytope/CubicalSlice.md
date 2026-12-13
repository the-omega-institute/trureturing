# Correlation for real order slices

## Abstract

Cubical integration transfers finite correlation to real order slices.

**Theorem 1.1 (Correlation for real order slices).**

Lean statement: `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_orderSlice_truncation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_orderSlice_truncation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lebesgue integration on an equal-volume cubical grid gives weighted sums over finite order slices. The grid indicators converge almost everywhere away from the coordinate and comparison boundaries. Dominated convergence transfers the finite truncation inequality to the real slice.

**Theorem 1.2 (Continuous FKG on the unit cube).**

Lean statement: `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_unitCube_fkg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_unitCube_fkg` (`✓ std3`). ∎

*Citation.* Samuel Karlin and Yosef Rinott (1980). *Classes of orderings of measures and related correlation inequalities. I. Multivariate totally positive distributions*. DOI: [10.1016/0047-259X(80)90065-2](https://doi.org/10.1016/0047-259X(80)90065-2).

*Commentary.*

Each equal-volume grid represents the weight and the two observables by their values at the left endpoints. This map preserves the coordinatewise meet and join. Finite FKG applied to these values gives the comparison of four weighted sums. Compactness gives a uniform bound for each continuous integrand and dominated convergence passes the comparison to the cube integrals. The omitted endpoint faces have zero product volume.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_orderSlice_truncation`
- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice.integral_unitCube_fkg`
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/FiniteSliceCorrelation](FiniteSliceCorrelation.md)
