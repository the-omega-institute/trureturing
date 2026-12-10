# Sharpness of the six-reading spectral bound

## Abstract

Sharpness of the six-reading spectral bound

**Theorem 1.1 (Six readings can vary quadratically while the state varies linearly).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness.six_readings_sharpness_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness.six_readings_sharpness_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a parameter ε between zero and one, the two-column Gram family has a positive semidefinite, trace-one density on the original eight addresses. Every normalized address reading is within ε² of its displayed reference value. The distance to a nearest pure state is exactly 9ε/(16 + 9ε). A trace-one orthogonal projector attains it, and every pure state is at least that far away. This separates the quadratic change of the six readings from the linear distance to pure states. [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1536)

**Theorem 1.2 (Every larger Hölder exponent fails in every neighbourhood).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness.six_readings_no_higher_holder_exponent`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness.six_readings_no_higher_holder_exponent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every exponent β greater than one half, every proposed constant K ≥ 0, and every positive radius, the witness family gives six readings with errors at most some δ inside that radius. The trace distance to each pure state exceeds K δ^β.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness.six_readings_no_higher_holder_exponent`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness.six_readings_sharpness_witness`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout](SixCellReadout.md)
- Dependency: [D5/S3/Quantum/PureState/TraceDistance](../../../Quantum/PureState/TraceDistance.md)
