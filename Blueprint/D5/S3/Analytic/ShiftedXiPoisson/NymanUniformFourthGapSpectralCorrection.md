# Uniform signed fourth-gap spectral correction

## Abstract

The signed correction retains the fourth-gap scale weight for every nonnegative spectral argument.

**Theorem 1.1 (Weighted signed spectral expansion).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSpectralCorrection.fourthGap_uniform_spectral_signed_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSpectralCorrection.fourthGap_uniform_spectral_signed_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix real exponents α, β, γ. For natural k ≥ 1, real 0 ≤ λ ≤ k and s ≥ 0, let Pₖ(s) be the order-k positive remainder of the rates 1 − λ/k, exp(α/k), exp(β/k), exp(γ/k). Put q = s/(1+s).

On the coordinate tetrahedron put h = 1−x−y−z, A = αx + βy + γz − λh and B = (α²x + β²y + γ²z)/2. Let I and L be the coordinate integrals of exp(A) and exp(A)(6 + B − A²/2). Let F be the coordinate triangle integral of exp(βx + γy − λ(1−x−y)). One C ≥ 0 depending only on the exponents bounds the absolute error of (1+s)Pₖ(s)/k³ from I + (L − q(αI + F))/k by C/[k²(1+λ)].

Removing the α rate by the resolvent identity raises the remainder order to k+1. The exact triangle integral at zero argument retains the original cutoff k. The extra power multiplies the affine base once, and its discrepancy from one is bounded by a constant times (1 + λh)/k. The pointwise exponential decay absorbs this factor before triangle integration. A second resolvent identity uses the weighted geometric bound at order k+2. The front factor contributes αI, and both shifted orders preserve the rates.

The result includes λ = 0 and λ = k, and applies to the four-rate remainder before the depth integral.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSpectralCorrection.fourthGap_uniform_spectral_signed_correction`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapSpectralCorrection](NymanBoundedFourthGapSpectralCorrection.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer](NymanFourthGapSpectralTransfer.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate](NymanSimplexEndpointRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSignedCorrection](NymanUniformFourthGapSignedCorrection.md)
