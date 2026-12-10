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

Given two four-row decompositions of a common normalized frame, a sufficiently small matching residual bounds the trace-normalized spectral deficit by 1536 times the squared residual.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.common_frame_normalized_spectral_deficit`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse.largest_square_of_unit_frame`
- Dependency: [D5/S3/Quantum/Matrix/CartesianVariance](../../../../../Quantum/Matrix/CartesianVariance.md)
- Dependency: [D5/S3/Quantum/Measurement/OverlapLowRankDistance](../../../../../Quantum/Measurement/OverlapLowRankDistance.md)
- Dependency: [D5/S3/Quantum/Schatten/SingularValueOrder](../../../../../Quantum/Schatten/SingularValueOrder.md)
