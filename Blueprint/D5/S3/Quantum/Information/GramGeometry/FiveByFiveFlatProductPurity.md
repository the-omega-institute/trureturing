# Sharp purity for real five-by-five flat product readings

## Abstract

The maximum purity for a real density matrix with flat five-by-five product readings is 89/625.

**Theorem 1.1 (The maximum purity is attained).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.sharp_normalized_flat_five_by_five_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.sharp_normalized_flat_five_by_five_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B be a real positive semidefinite matrix of trace one on the tensor product of two five-dimensional real spaces. Assume the expectation on every product vector is the product of the squared norms divided by 25. The largest possible trace of B squared is 89/625.

A positive semidefinite square root reduces the upper bound to a norm composition with raw covariance trace 25. The leading eigenvalue bounds and the two tail prefix inequalities bound the sum of squared eigenvalues by 89. Restricting octonion multiplication to the first five basis vectors in each input realizes equality. Its nonzero raw spectrum is 5, 4, 4, 4, 2, 2, 2, 2.

**Theorem 1.2 (Equality fixes the ordered spectrum).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.raw_spectrum_of_maximal_flat_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.raw_spectrum_of_maximal_flat_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real positive semidefinite matrix in the same flat-product fiber with purity 89/625 has raw eigenvalues 5, 4, 4, 4, 2, 2, 2, 2 followed by seventeen zeros. The raw matrix is 25 times the state. The statement selects each entry in the nonincreasing order.

Equality in the squared-sum comparison forces equality in the spectral majorization bound. The leading and fifth-eigenvalue constraints then identify the entire maximizing sequence. Conversely, the frozen spectral trace identity gives purity 89/625 for a real positive semidefinite matrix with this raw spectrum. The eight specified entries have squared sum 89.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.raw_spectrum_of_maximal_flat_purity`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.sharp_normalized_flat_five_by_five_purity`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression](../../AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum](RealFiveByFiveLeadingSpectrum.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum](RealFiveByFiveTailSpectrum.md)
- Dependency: [D5/S3/QuantumBounds/SpectralTracePrefix](../../../QuantumBounds/SpectralTracePrefix.md)
