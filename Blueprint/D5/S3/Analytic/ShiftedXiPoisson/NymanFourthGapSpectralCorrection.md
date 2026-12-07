# First spectral correction of the fourth-gap remainder

## Abstract

The first cutoff correction of the four-rate remainder at every nonnegative spectral argument.

**Theorem 1.1 (Signed coefficient uniform in the spectral argument).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralCorrection.fourthGap_spectral_first_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralCorrection.fourthGap_spectral_first_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Victor Guillemin and Shlomo Sternberg (2007). *Riemann sums over polytopes*. DOI: [10.5802/aif.2330](https://doi.org/10.5802/aif.2330). URL: <https://aif.centre-mersenne.org/item/AIF_2007__57_7_2183_0/>.

*Commentary.*

Fix real face exponents α, β and γ. Let L(a,b) be the integral of exp(at+b(1−t)) on the unit segment. Let A be the exponential integral on the unit triangle, S = L(α,β) + L(β,γ) + L(γ,α), and D = L(α,β) + γA.

For k ≥ 1, 0 ≤ r < 1 and s ≥ 0, multiply the order-k remainder for [r, exp(α/k), exp(β/k), exp(γ/k)] by (1−r)(1+s)/k². The result differs from A by the first correction [S/2 − rD/(1−r) − s(αA + L(β,γ))/(1+s)]/k and an error of at most C/[k²(1−r)²]. The constant C depends only on the exponents.

Removing exp(α/k) in the exact recurrence separates the shifted three-rate remainder at order k+1. Its leading term follows from the two-rate divided difference and the geometric first moment. The formula when the two rates coincide supplies that case. The Taylor coefficient of exp(α/k) and the shifted three-rate term both multiply s/(1+s).

The spatial correction is recovered at s = 0. On an interval of fourth rates bounded away from one, the remainder is bounded by a constant times k⁻². Fixed-tail and depth corrections are needed to identify the first correction of the integrated mass.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralCorrection.fourthGap_spectral_first_correction`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapLatticeCorrection](NymanFourthGapLatticeCorrection.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer](NymanFourthGapSpectralTransfer.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting](NymanTwoGapSplitting.md)
