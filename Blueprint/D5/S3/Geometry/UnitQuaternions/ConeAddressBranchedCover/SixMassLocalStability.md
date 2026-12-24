# Local trace-distance stability for six address readings

## Abstract

Local trace-distance stability for six address readings

**Theorem 1.1 (A square-root bound on distance to the nearest pure state).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability.local_trace_distance_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability.local_trace_distance_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a positive semidefinite, trace-one matrix on the eight addresses. Suppose each of its six normalized address masses is within delta of the reference readings (7/48, 5/48, 1/12, 1/6, 5/24, 7/24), with delta at most one millionth. The absolute error in any slot implies delta is nonnegative. A nearest pure state exists and its trace distance is at most 600 times the square root of delta.

Each coarse mass sums two readings. Bounds for the three shares and the coarse cosine give a linear bound on the residual measured at parameter one half. The spectral estimate and the closest pure spectral projector turn this into the trace-distance bound.

**Theorem 1.2 (A linear distance bound at exact coarse saturation).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability.local_exact_coarse_trace_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability.local_exact_coarse_trace_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose that the cross-side mass equals twice the geometric mean of the two side masses. When all six readings lie within δ of the reference table and δ is at most one millionth, a nearest pure-state projector lies within trace distance 98304 δ. The same projector minimizes distance over all pure states.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability.local_exact_coarse_trace_distance`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability.local_trace_distance_bound`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability](SixMassSpectralStability.md)
- Dependency: [D5/S3/Quantum/PureState/TraceDistance](../../../Quantum/PureState/TraceDistance.md)
