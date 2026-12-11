# Twelve directions and retained-block compression

## Abstract

Uniform moments of twelve directions control two retained-block readouts.

**Theorem 1.1 (Bilinear contraction).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.average_quadratic_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.average_quadratic_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two real four-by-four matrices A and B, the average of the product of their two quadratic readouts equals (tr(A)tr(B) plus the entry pairing plus the entry pairing with B transposed) divided by twenty-four.

**Theorem 1.2 (Compression from Gram deficits).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_of_skewProjection`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_of_skewProjection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write F(M) for tr(MᵀM) and K(T) for (T − Tᵀ)/2. For real four-by-four matrices D, U, J and T, assume Jᵀ = −J, JᵀJ = I, (K(T) + JK(T)J)/2 = 0 and 8 − F(D) − F(U) ≤ ε. For each of the twelve directions v = (e_i ± e_j)/sqrt(2) with i < j, assume ((Dv)·(Tv))² + ((Uv)·(Tv))² ≤ 2 − ‖Dv‖² − ‖Uv‖² and ‖v−Dv‖² + ‖Jv−Uv‖² ≤ q. For t > 0, the estimate is (1−3(1+1/t)q)F(T) + (tr(T)² + tr(JᵀT)²)/2 ≤ 3(1+t)ε.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.average_quadratic_mul`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_of_skewProjection`
