# Exact trace norm at zero regularization

## Abstract

Exact full trace norm of the zero-regularizer Cauchy input tail.

**Theorem 1.1 (Exact full trace norm of the Cauchy tail at zero).**

$$\forall m,N:\mathbb{R}, 0\le m\implies 0< N\implies \exists hK:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(0, m, \operatorname{Ioi}\left(N\right)\right), 2, \mu\times \mu\right), \exists hD:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(0, m, \operatorname{Ioi}\left(N\right)\right), hK\right)\right), \operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(0, m, \operatorname{Ioi}\left(N\right)\right), hK\right), hD\right) = \operatorname{log}\left(\sqrt{1+\frac{m}{N}}+\sqrt{\frac{m}{N}}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailZero.cauchy_corner_tail_zero_trace_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On complex Lebesgue L² of the real line, the kernel is i/(u + v) on (0, m) × (N, ∞) and zero elsewhere. The formula includes m = 0, where the output interval is empty and the operator is zero.

For m > 0, put H = √(m(N + m)), k = H − m, c = 2H and b = 1 + 2m/k. The output coordinate c/(u + k) − 1 and the input coordinate c/(v − k) + 1 each range over (1, b). Weight the Laplace features by the square roots of the absolute derivatives of these coordinates. Their cross product gives the physical kernel up to the phase i, and scalar substitution gives identical Gram operators on the time variable.

Writing F and G for the output and input feature operators, the equality FF* = GG* gives |F*G| = G*G by uniqueness of the positive square root. Its trace is the squared Hilbert–Schmidt norm of G. Integrating in time and substituting the input coordinate gives the integral of 1/(2r) over (1, b), which equals half the logarithm of b.

This is the trace-norm identity for the physical cutoff in Omega Unification, Appendix H. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7665216478

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailZero.cauchy_corner_tail_zero_trace_norm`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTailContinuity](CauchyCornerTailContinuity.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Banach](../../Quantum/Analysis/TraceClass/Banach.md)
