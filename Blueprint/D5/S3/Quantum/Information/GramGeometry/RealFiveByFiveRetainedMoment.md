# Twelve directions and retained-block compression

## Abstract

Uniform moments of twelve directions bound retained-block energy, including a trace-deficit correction for real linear pencils.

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

**Theorem 1.3 (Pointwise Gram bound with test defect).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.pointwise_gram_with_test_defect_of_aligned_pencil`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.pointwise_gram_with_test_defect_of_aligned_pencil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a real linear pencil on ℝ⁵ with real five-by-five matrix values, with ‖A(z)y‖² ≤ ‖z‖²‖y‖² for all z and y. Take unit coefficients a, b and c with a·c = b·c = 0. Let D, U and T be the upper-left four-by-four blocks of A(a), A(b) and A(c), respectively. For each of the twelve directions v, write δ(v) = 2 − ‖Dv‖² − ‖Uv‖². Then ((Dv)·(Tv))² + ((Uv)·(Tv))² ≤ δ(v)(1 − ‖Tv‖²).

**Theorem 1.4 (Compression with the mixed deficit).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_with_test_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_with_test_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the skew-isometry, zero skew-projection, trace-deficit and directional-error hypotheses of the compression estimate, and take t > 0. Use the pointwise hypothesis ((Dv)·(Tv))² + ((Uv)·(Tv))² ≤ δ(v)(1 − ‖Tv‖²) for every direction v, where δ(v) = 2 − ‖Dv‖² − ‖Uv‖². Then (1−3(1+1/t)q)F(T) + (tr(T)² + tr(JᵀT)²)/2 + (1+t)∑ᵥ δ(v)‖Tv‖² ≤ 3(1+t)ε.

**Theorem 1.5 (Compression with the actual trace deficit).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_with_trace_deficit_of_aligned_pencil`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_with_trace_deficit_of_aligned_pencil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take D, U and T from the contractive pencil and unit coefficients of the pointwise Gram bound. Keep the skew-isometry, zero skew-projection and directional-error hypotheses, take t > 0, and write Δ = 8 − F(D) − F(U) with Δ ≤ ε. The estimate is (1−3(1+1/t)q+(1+t)Δ/2)F(T) + (tr(T)² + tr(JᵀT)²)/2 ≤ 3(1+t)ε.

**Theorem 1.6 (Signed fourth moment on a four-plane).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.signed_fourth_moment_projector`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.signed_fourth_moment_projector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P and H be real symmetric five-by-five matrices, and let K be skew. Assume (xᵀPy)² + (xᵀ(H+K)y)² ≤ ‖x‖²‖y‖² for every x and y. For a real orthonormal four-frame V, put R = VVᵀ and B(A,C) = tr(RAR)tr(RCR) + 2tr(RARCR). Set L = I − P², S = I − H² − KᵀK, T = HK − KH, M = (PH + HP)/2 and N = (PK − KP)/2. Then B(M,M) + B(N,N) + |2B(M,N) + B(L,T)| ≤ B(L,S).

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.average_quadratic_mul`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.pointwise_gram_with_test_defect_of_aligned_pencil`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_of_skewProjection`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_with_test_defect`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.retained_energy_estimate_with_trace_deficit_of_aligned_pencil`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRetainedMoment.signed_fourth_moment_projector`
