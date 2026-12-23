# Exact fourth-moment table certificate

## Abstract

Exact fourth-moment table certificate

**Theorem 1.1 (The rational replay computes the total mass and the fourth moment).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.check_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.check_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite list sums compute both rational components of the fourth moment. The checked geometric input supplies the held and shuffled moments used in the independent-clock proof.

**Theorem 1.2 (Independent draws retain both angular marginals).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.same_marginals`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.same_marginals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the shuffled cell weights over the fourth digit returns the mass of each first-frame address. Summing over the first-frame addresses returns the mass of each fourth digit.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.check_iff`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.same_marginals`
- Dependency: [D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/Observability](Observability.md)
