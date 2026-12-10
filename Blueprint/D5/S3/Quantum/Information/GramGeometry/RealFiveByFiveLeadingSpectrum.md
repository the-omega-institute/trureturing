# Leading eigenvalues of real five-by-five norm compositions

## Abstract

Leading covariance eigenvalues of real five-by-five norm compositions.

**Theorem 1.1 (The first eigenvalue is at most five).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.top_eigenvalue_le_five`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.top_eigenvalue_le_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two five-dimensional inputs and any nonempty finite output, norm composition makes every unit output slice a contraction. Its squared Frobenius norm is at most five, including the slice along the leading covariance eigenvector.

**Theorem 1.2 (The second eigenvalue is at most four).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.second_eigenvalue_le_four`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.second_eigenvalue_le_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For output dimension at least two, the unit circle in the leading two-dimensional eigenspace contains a singular slice. Its determinant has opposite signs at antipodal points unless one is already zero. The singular contraction has squared Frobenius norm at most four.

**Theorem 1.3 (Contracting slices give a covariance trace bound).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.contraction_slice_covariance_trace_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.contraction_slice_covariance_trace_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every unit direction gives a contracting five-by-five slice, the largest covariance eigenvalue is at most five and all others are at most four. In dimension m at least two, the trace is therefore at most 4m + 1. The rectangular Gram bound applies this estimate after output compression.

**Theorem 1.4 (The fifth eigenvalue is bounded by the first).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For output dimension at least five and leading covariance eigenvalue λ₁ ≥ 4, the fifth eigenvalue is at most 4 − 2√(λ₁ − 4). Orthogonal input changes diagonalize the leading slice. The second through fifth eigendirections supply a unit slice with alternating rank at most two, and Bessel's inequality bounds its symmetric part.

**Theorem 1.5 (The squared trace sharpens the fifth eigenvalue bound).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_squared_trace_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_squared_trace_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For λ₁ ≥ 4, the fifth covariance eigenvalue is at most 7 − (4 + √(λ₁ − 4))²/5. Summing the squared Bessel inequalities in the symmetric slice eigenbasis retains the square of the leading slice trace by Cauchy–Schwarz.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.contraction_slice_covariance_trace_le`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_bound`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_squared_trace_bound`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.second_eigenvalue_le_four`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum.top_eigenvalue_le_five`
- Dependency: [D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds](../../../LinearAlgebra/Matrix/RealSkewSpectralBounds.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/SkewFiveRankTwo](../../../LinearAlgebra/Matrix/SkewFiveRankTwo.md)
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
- Dependency: [D5/S3/QuantumBounds/SpectralTracePrefix](../../../QuantumBounds/SpectralTracePrefix.md)
