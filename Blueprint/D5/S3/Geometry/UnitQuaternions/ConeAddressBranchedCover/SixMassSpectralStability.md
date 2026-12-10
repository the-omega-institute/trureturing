# Spectral concentration from six address readings

## Abstract

Spectral concentration from the six address readings

**Theorem 1.1 (Leading eigenvalue from a six-reading residual).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a trace-one positive semidefinite matrix on the eight addresses with positive first-side, second-side and cross-side masses. The equal-corner shares and the coarse cosine determine the residual for a parameter strictly between zero and one. That residual is nonnegative. When the resulting tail error is below one, it gives a lower bound on the largest eigenvalue.

In an eight-column Gram factorization, sum and normalize the four row outer products on each side. Their squared and paired Frobenius products reproduce the measured masses and shares. Centering the two families controls a rank-one comparison at some corner. Ordered spectral perturbation and the trace-one condition turn the tail estimate into the claimed leading eigenvalue bound.

**Theorem 1.2 (The spectral bound with the two address sides interchanged).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings_swapped`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings_swapped` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Interchanging the two sides exchanges their measured masses and equal-corner shares and fixes the cross-side entries. The basis permutation preserves positivity, trace and the ordered eigenvalues of the original density, so the same residual test applies in the reverse order.

**Theorem 1.3 (A leading eigenvalue above ninety-seven percent).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.half_parameter_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.half_parameter_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At parameter one half, a coarse cosine at least one minus one millionth and a residual at most one millionth imply that the largest eigenvalue is strictly above ninety-seven hundredths. The calculation uses positive measured group masses and the fact that their sum is one.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.half_parameter_certificate`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_from_six_readings_swapped`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CoarseMassRegion](CoarseMassRegion.md)
- Dependency: [D5/S3/Quantum/Matrix/CartesianVariance](../../../Quantum/Matrix/CartesianVariance.md)
- Dependency: [D5/S3/Quantum/Measurement/OverlapLowRankDistance](../../../Quantum/Measurement/OverlapLowRankDistance.md)
- Dependency: [D5/S3/Quantum/Schatten/SingularValueOrder](../../../Quantum/Schatten/SingularValueOrder.md)
