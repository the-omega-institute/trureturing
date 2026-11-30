# Mellin–Plancherel on the Nyman half-line

## Abstract

Mellin–Plancherel on the Nyman half-line

**Theorem 1.1 (Critical-line Mellin energy equals the half-line squared norm).**

Lean statement: `D5/S3/Weil/Analytic/NymanMellinL2.mellin_critical_norm_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanMellinL2.mellin_critical_norm_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Commentary.*

Let f be a complex L2 function on the positive half-line with Lebesgue measure. Assume that its Mellin integral at 1/2 is absolutely convergent. The integral of the squared modulus of its Mellin transform at 1/2 minus 2πiξ, over real Fourier frequencies ξ, equals the squared half-line L2 norm of f.

Under x = exp(u), the factor exp(u/2) converts half-line Lebesgue L2 to additive Lebesgue L2. The exponential change of variables also preserves the almost-everywhere identification needed to define this isometry on L2 classes. The inverse sends a measurable representative g to x ↦ exp(−log(x)/2) g(log(x)) on the positive half-line.

Absolute convergence at the real midpoint makes the logarithmic half-density integrable. Its ordinary Fourier integral agrees almost everywhere with its L2 Fourier transform by the whole-line Fourier agreement theorem. The Mellin substitution and Fourier Plancherel then give the stated identity.

The identity transfers a critical-line error estimate to an error in the Nyman norm. For the natural-dilation convergence argument it requires a separate estimate on the Mellin transforms of the damped Möbius sums.

## References

- Truth anchor: `D5/S3/Weil/Analytic/NymanMellinL2.mellin_critical_norm_sq`
- Dependency: [D5/S3/Analytic/Dilation/MellinDilationFlow](../../Analytic/Dilation/MellinDilationFlow.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanTailCentering](../../Observer/Hilbert/NymanTailCentering.md)
- Dependency: [D5/S3/Weil/ZetaGamma/FormCore/LineFourier](../ZetaGamma/FormCore/LineFourier.md)
