# Sharp prefix depth under uniform planar area

## Abstract

Uniform planar area on the root triangle and exact prefix depth.

**Theorem 1.1 (Area probability for arbitrary boundary assignments).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.any_tie_convention_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.any_tie_convention_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cells cover the root triangle and different cells intersect only in measure-zero sets. Any assignment of shared boundary points yields the same normalized Lebesgue area for each decoded label.

**Theorem 1.2 (The exact least worst-case depth).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_optimal_depth`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_optimal_depth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the ten target phases, the least fixed bound on the required number of digits is four. Shorter stopped outputs can be treated as constant on their extensions to the bound.

**Theorem 1.3 (The central prefix must be refined).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_central_refinement`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_central_refinement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In every depth-four realization, each of the two phases of mass twenty-five over two hundred fifty-six receives an odd number of the four children of the central prefix three-three-three.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.any_tie_convention_probability`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_central_refinement`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader.planar_reader_optimal_depth`
- Dependency: [D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader](FiniteReader.md)
