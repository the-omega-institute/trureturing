# Trace-norm continuity of a Cauchy corner tail

## Abstract

Full trace-norm continuity in the real regularizer of a Cauchy input tail.

**Theorem 1.1 (Full trace-norm estimate for two real regularizers).**

$$\forall a,c,m,N:\mathbb{R}, 0\le m\implies 0< N\implies \exists hA:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), 2, \mu\times \mu\right), \exists hC:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(c, m, \operatorname{Ioi}\left(N\right)\right), 2, \mu\times \mu\right), \exists tA:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), hA\right)\right), \exists tC:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(c, m, \operatorname{Ioi}\left(N\right)\right), hC\right)\right), \exists tD:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), hA\right)-\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(c, m, \operatorname{Ioi}\left(N\right)\right), hC\right)\right), \operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), hA\right)-\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(c, m, \operatorname{Ioi}\left(N\right)\right), hC\right), tD\right) \le \frac{\left|a-c\right|}{2 \cdot N} \cdot \sqrt{\frac{2 \cdot m}{N+2 \cdot m}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailContinuity.cauchy_corner_tail_regularizer_trace_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The operators act on complex Lebesgue L² of the real line. Each kernel is the reciprocal of a − i(u + v), with the corresponding real regularizer, on (0, m) × (N, ∞) and zero elsewhere. The statement applies at zero and negative regularizers and includes the empty output interval at m = 0.

The difference of the physical kernels is the composition of two Hilbert–Schmidt kernels. Each contains a square-root time weight and a decaying exponential, with the spatial decay split at N/2. The input factor also contains i times the difference of the unit complex phases divided by time. The exact Laplace integral recovers the kernel difference, and the unit-circle chord bound controls that multiplier by |a − c|. Before the multiplier, the squared factor energies are m/[N(N+2m)] and 1/(2N). The trace-ideal product inequality gives the bound. Kernel linearity and comparison with regularizer 1 give the individual trace-class witnesses.

This estimate applies to the physical cutoff in Omega Unification, Appendix H. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7665216478

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailContinuity.cauchy_corner_tail_regularizer_trace_norm`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTail](CauchyCornerTail.md)
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernelLinearity](../../Quantum/Analysis/NullConeGravity/IntegralKernelLinearity.md)
