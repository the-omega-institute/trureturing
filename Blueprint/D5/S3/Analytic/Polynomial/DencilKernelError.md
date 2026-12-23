# Error in Dencil's smooth beta kernel

## Abstract

Integrated beta remainder and radial bounds for Dencil's smooth kernel.

Use the beta normalization of Section 20.1 of arXiv:2612.04540v1. Write k = n−2, d = (k+1)/(k+1+t), and η(R) = g(R) − d(1+R)^(t−1). All complex powers are principal powers.

**Theorem 1.1 (Integrated derivative under the beta density).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilKernelError.normalizedBetaError_eq_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilKernelError.normalizedBetaError_eq_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 and Re R ≥ 0, η(R) is d/(1+R) times the Beta(k+1+t, 1−t) expectation of tR ∫₁^(1/y) (1+aR)^(t−1) da. The inner integral comes from differentiating (1+aR)^t in a. Centering by (1+R)^t gives the stated remainder, including at R = 0.

**Theorem 1.2 (Pointwise bound on the right half-plane).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilKernelError.norm_normalizedBetaError_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilKernelError.norm_normalizedBetaError_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k > 0, put ε = (1−t)/k. The error has modulus at most ε|R|/|1+R| on the closed right half-plane. Along the inner integral |1+aR| ≥ 1, so the principal power of exponent t−1 has modulus at most one. The beta expectation of 1/y−1 is (1−t)/(k+t), by the ratio of shifted beta masses.

**Theorem 1.3 (Weighted radial bounds).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilKernelError.norm_radial_normalizedBetaError_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilKernelError.norm_radial_normalizedBetaError_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For |r| = 1 and Re r ≥ a ≥ 0, put b = a/(1+a). On 0 ≤ s ≤ 1, the bound for |η(sr)| is ε(s−bs²), since |1+sr| ≥ 1+as. Integration against 1, 1−s, and s gives the constants 1/2−b/3, 1/6−b/12, and 1/3−b/4, respectively, each multiplied by ε. At a = 1/2 the constants are 7/18, 5/36, and 1/4. At a = 0 they are 1/2, 1/6, and 1/3.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilKernelError.norm_normalizedBetaError_le`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilKernelError.norm_radial_normalizedBetaError_le`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilKernelError.normalizedBetaError_eq_integral`
- Dependency: [D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation](DencilNormalizedCorrelation.md)
