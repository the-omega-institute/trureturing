# Spectrum of the fixed five-by-five Gram perturbation

## Abstract

The reference spectrum and the leading-eigenvalue defect of a fixed real Gram perturbation.

**Theorem 1.1 (Leading-eigenvalue defect ratio).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefectSpectrum.concrete_perturbation_ratio_of_pos_lt_quarter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefectSpectrum.concrete_perturbation_ratio_of_pos_lt_quarter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On Fin 5 × Fin 5, let S and W be the real casts of the fixed rational matrices SQ = I + A + C + D and WQ = (2/25)A + (1/10)C + (1/25)D. Write R(t) = S − tW. The decreasing raw spectrum of S is 5, 4, 4, 4, 2, 2, 2, 2 followed by 17 zeros. For 0 < t < 1/4, the real symmetric Weyl bound separates the top root of the invariant plane from the second eigenvalue of R(t).

For 0 < t < 1/4, let h = 5 − λmax(R(t)). Then h > 0 and 125/44 < ‖S − R(t)‖²_F/h² ≤ 125/44 + t/100. The squared Frobenius numerator is (44/125)t².

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefectSpectrum.concrete_perturbation_ratio_of_pos_lt_quarter`
- Dependency: [D5/S3/SpectralTopology/RealSymmetricEigenvaluePerturbation](../../../SpectralTopology/RealSymmetricEigenvaluePerturbation.md)
