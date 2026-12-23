# Uniform signed fourth-gap lattice correction

## Abstract

The signed fourth-gap lattice error decays with both cutoff order and fourth-gap scale.

**Theorem 1.1 (Signed lattice expansion at zero spectral argument).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSignedCorrection.fourthGap_uniform_lattice_signed_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSignedCorrection.fourthGap_uniform_lattice_signed_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix three real exponents α, β, γ. For every integer k ≥ 1 and real 0 ≤ λ ≤ k, let P be the order-k positive remainder of the four rates 1 − λ/k, exp(α/k), exp(β/k), exp(γ/k), evaluated at spectral argument zero.

On the coordinate tetrahedron with x₁, x₂, x₃ ≥ 0 and x₁+x₂+x₃ ≤ 1, put h = 1−x₁−x₂−x₃, A = αx₁ + βx₂ + γx₃ − λh, and B = (α²x₁ + β²x₂ + γ²x₃)/2. Let I be the coordinate integral of exp(A), and L the coordinate integral of exp(A)(6 + B − A²/2). One C ≥ 0 depending only on the exponents bounds (1 + λ)|P/k³ − I − L/k| by C/k² throughout this range. The same bound holds for 1 + λ times the coordinate integral of the absolute difference between the normalized affine power and exp(A)(1 + (6 + B − A²/2)/k).

The exact affine-power representation gives the normalization (k+1)(k+2)(k+3)/k³ multiplying the k-th power of x₁ exp(α/k) + x₂ exp(β/k) + x₃ exp(γ/k) + h(1 − λ/k). Compare the affine base to exp(A/k). Their difference has coefficient B − A²/2 at order k⁻². The quadratic remainder for powers keeps the common exponential cap. The polynomial in λh is absorbed by half the normal decay, leaving an integrable bound C exp(−λh/2)/k². The integral of the remaining exponential is bounded after multiplication by 1 + λ.

Both r = 1 at λ = 0 and r = 0 at λ = k are included. The result concerns the four-rate remainder at zero argument.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSignedCorrection.fourthGap_uniform_lattice_signed_correction`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapCorrection](NymanBoundedFourthGapCorrection.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGap](NymanUniformFourthGap.md)
