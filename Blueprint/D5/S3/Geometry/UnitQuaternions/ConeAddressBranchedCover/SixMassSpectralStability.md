# Spectral concentration from six address readings

## Abstract

Spectral concentration from the six address readings

**Theorem 1.1 (Leading eigenvalue from a six-reading residual).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a trace-one positive semidefinite matrix on the eight addresses with positive first-side, second-side and cross-side masses. Write x, y and z for the three masses and α, β and γ for their equal-corner shares. Fix 0 < t < 1. Set c = z/(2√(xy)), d = √(2(1 − c)), D = β − 1/4 + t²(α − 1/4) − 2tc(γ − 1/4), and e = (√x + √y)(2√D + d)/(1 − t) + √y d. Then D ≥ 0. When e < 1, the largest eigenvalue is at least √(1 − e²)/(√(1 − e²) + √7 e).

In an eight-column Gram factorization, sum and normalize the four row outer products on each side. Their squared and paired Frobenius products reproduce the measured masses and shares. Centering the two families controls a rank-one comparison at some corner. Ordered spectral perturbation and the trace-one condition turn the tail estimate into the claimed leading eigenvalue bound.

**Theorem 1.2 (The spectral bound with the two address sides interchanged).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings_swapped`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings_swapped` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the same setting, interchange x and y and interchange α and β. The cross-side mass z, share γ and coarse cosine c are fixed. The resulting residual D′ = α − 1/4 + t²(β − 1/4) − 2tc(γ − 1/4) is nonnegative. Set e′ = (√x + √y)(2√D′ + d)/(1 − t) + √x d. If e′ < 1, the largest eigenvalue of the original density is at least √(1 − e′²)/(√(1 − e′²) + √7 e′).

**Theorem 1.3 (A leading eigenvalue above ninety-seven percent).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.half_parameter_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.half_parameter_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At parameter one half, a coarse cosine at least one minus one millionth and a residual at most one millionth imply that the largest eigenvalue is strictly above ninety-seven hundredths. The calculation uses positive measured group masses and the fact that their sum is one.

**Theorem 1.4 (A leading eigenvalue bound at exact coarse saturation).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_exact_coarse_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_exact_coarse_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coarse saturation forces the two normalized side frames to coincide. The common-frame residual D is nonnegative, and the largest eigenvalue is at least 1 − 1536 D for the full positive-coarse-mass domain. The shared-frame estimate controls the trace of the spectral tail.

**Theorem 1.5 (Rank bounds on the exact coarse boundary).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.centred_endpoint_density_rank_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.centred_endpoint_density_rank_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a trace-one positive density with positive side masses and coarse saturation, equality in the centred overlap bound implies rank at most four. The rank is at most one when either share equals the minimal quarter or the two shares differ. It is at most two when the cross-side share lies below one quarter.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.centred_endpoint_density_rank_bounds`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.half_parameter_certificate`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_exact_coarse_boundary`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings_swapped`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CoarseMassRegion](CoarseMassRegion.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound](SixMassSpectralStability/FrameBound.md)
- Dependency: [D5/S3/Quantum/Matrix/CartesianVariance](../../../Quantum/Matrix/CartesianVariance.md)
