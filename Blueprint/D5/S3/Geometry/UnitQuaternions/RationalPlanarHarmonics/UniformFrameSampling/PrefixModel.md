# The deterministic decoder preserves an assigned label

## Abstract

The deterministic decoder preserves an assigned label

**Theorem 1.1 (Assigned labels persist after an additional frame).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel.decode_persistent`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel.decode_persistent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An already assigned prefix contributes all 64 children to the same label. The pending prefixes supply the new assignments.

**Theorem 1.2 (The assigned prefix counts reach their floors).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel.attaining_resolved_count`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel.attaining_resolved_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite bijection sends each assigned prefix to one slot of its label, with the requested floor count of slots at every depth.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel.attaining_resolved_count`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel.decode_persistent`
- Dependency: [D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader](../../PlanarPhaseAddress/FiniteReader.md)
