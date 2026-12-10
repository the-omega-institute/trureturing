# Leading eigenvalue of a normalized pair of four-row frames

## Abstract

Leading eigenvalue of a normalized pair of four-row frames

**Theorem 1.1 (Residual estimate for the normalized frame spectrum).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.normalized_frame_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.normalized_frame_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A and B be the sums of two families of four positive semidefinite eight-dimensional matrices. The terms in the second family have rank at most one. The Frobenius norms of A, B and H = √x A + √y B are one, where x and y are nonnegative. Let α and β be the sums of squared term norms. Write c for the trace pairing of A and B and cγ for the sum of the paired term trace pairings.

For 0 ≤ t < 1, set D = β − 1/4 + t²(α − 1/4) − 2tc(γ − 1/4), d = √(2(1 − c)), and e = (√x + √y)(2√D + d)/(1 − t) + √y d. Then H is positive semidefinite and D ≥ 0. When e < 1, the ratio of the largest eigenvalue of H to its trace is at least √(1 − e²)/(√(1 − e²) + √7 e).

**Theorem 1.2 (Nonnegative scaling of the ordered eigenvalues).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.sortedEigen_smul_at`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.sortedEigen_smul_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each index of a finite Hermitian complex matrix, the corresponding ordered eigenvalue of its nonnegative real scalar multiple equals the original ordered eigenvalue times the scalar.

**Theorem 1.3 (Equal normalized side frames at coarse saturation).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.exact_coarse_boundary_frame_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.exact_coarse_boundary_frame_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two normalized four-row frames with cross trace one have the same sum. The oriented matching share residual is nonnegative and controls the trace-normalized spectral deficit by 1536 times its value. The rank-four bound also covers the larger residual regime.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.exact_coarse_boundary_frame_bound`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.normalized_frame_bound`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound.sortedEigen_smul_at`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound/ExactCoarse](FrameBound/ExactCoarse.md)
- Dependency: [D5/S3/Quantum/Matrix/CartesianVariance](../../../../Quantum/Matrix/CartesianVariance.md)
- Dependency: [D5/S3/Quantum/Measurement/OverlapLowRankDistance](../../../../Quantum/Measurement/OverlapLowRankDistance.md)
- Dependency: [D5/S3/Quantum/Schatten/SingularValueOrder](../../../../Quantum/Schatten/SingularValueOrder.md)
