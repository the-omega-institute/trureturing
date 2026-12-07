# Sharp prefix depth under uniform planar area

## Abstract

Uniform planar area on the root triangle and exact prefix depth.

**Theorem 1.1 (Area probability for arbitrary boundary assignments).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.any_tie_convention_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.any_tie_convention_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cells cover the root triangle and different cells intersect only in measure-zero sets. Every owner that assigns each root point to a depth-n cell containing it yields the same normalized area for each rational unit phase, regardless of the choices at shared boundary points.

**Theorem 1.2 (The exact least worst-case depth).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_optimal_depth`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_optimal_depth` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Prime Octant Records, optimal depth of a planar phase reader*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md>.

*Commentary.*

For the ten target phases, the least fixed bound on the required number of digits is four. Shorter stopped outputs can be treated as constant on their extensions to the bound.

**Theorem 1.3 (The central prefix must be refined).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_central_refinement`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_central_refinement` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Prime Octant Records, optimal depth of a planar phase reader*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/d4b7ca48db31321066af356ca4d3080700396dfc/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md>.

*Commentary.*

In every depth-four realization, each of the two phases of mass twenty-five over two hundred fifty-six receives an odd number of the four children of prefix 333. In particular two such children have different labels, so the prefix cannot return one constant label.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.any_tie_convention_probability`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_central_refinement`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_optimal_depth`
- Dependency: [D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader](FiniteReader.md)
