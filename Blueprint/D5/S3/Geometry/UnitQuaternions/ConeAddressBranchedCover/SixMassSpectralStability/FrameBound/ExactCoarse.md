# Spectral stability for a common frame

## Abstract

Spectral stability for a common frame

**Theorem 1.1 (The largest eigenvalue of a unit Frobenius frame).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.largest_square_of_unit_frame`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.largest_square_of_unit_frame` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive semidefinite matrix of unit Frobenius norm, the dimension times the square of a largest eigenvalue is at least one.

**Theorem 1.2 (Trace-normalized spectral deficit for two decompositions).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.common_frame_normalized_spectral_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.common_frame_normalized_spectral_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two decompositions of a common unit Frobenius frame in dimension eight, with any finite set of row indices. Let D bound the sum of the squared Frobenius norms of the centered row residuals. If the square root of D is at most one sixteenth of the leading eigenvalue, the trace-normalized spectral deficit is at most 1536 D.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.common_frame_normalized_spectral_deficit`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.largest_square_of_unit_frame`
- Dependency: [D5/S3/Quantum/Matrix/CartesianVariance](../../../../../Quantum/Matrix/CartesianVariance.md)
- Dependency: [D5/S3/Quantum/Measurement/OverlapLowRankDistance](../../../../../Quantum/Measurement/OverlapLowRankDistance.md)
- Dependency: [D5/S3/Quantum/Schatten/SingularValueOrder](../../../../../Quantum/Schatten/SingularValueOrder.md)
