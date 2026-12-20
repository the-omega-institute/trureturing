# First squared spectral moment of the Cauchy tail

## Abstract

Exact first squared spectral moment and signed-shift loss of the physical Cauchy tail.

**Theorem 1.1 (Exact moment, shift comparison and fourth-order bound).**

$$\begin{gathered}\forall m,N:\mathbb{R}, 0\le m\implies 0< N\implies\\{}\exists hK:(\forall a:\mathbb{R}, \operatorname{MemLp}\left(\operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), 2, \mu\times \mu\right)),\\{}\operatorname{let} \operatorname{D}\left(a\right):=\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), \operatorname{hK}\left(a\right)\right),\\{}\operatorname{let} \operatorname{E}\left(a\right):=\Re \operatorname{trace}\left(\operatorname{D}\left(a\right)^{*}\operatorname{D}\left(a\right), \operatorname{isTraceClassStarMulSelfOfIsHilbertSchmidt}\left(\operatorname{integralKernelOpHilbertSchmidt}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), \operatorname{hK}\left(a\right)\right)\right)\right),\\{}(\forall a, \operatorname{E}\left(a\right)=\int_{(0,m)\times (N,\infty)}\frac{1}{(u+v)^{2}+a^{2}} du dv) \land\\{}(\forall a,c, \operatorname{E}\left(c\right)<\operatorname{E}\left(a\right)\iff 0<m\land |a|<|c|) \land\\{}(\forall a,c, \operatorname{E}\left(c\right)=\operatorname{E}\left(a\right)\iff m=0\lor |a|=|c|) \land\\{}\operatorname{E}\left(0\right)=\operatorname{log}\left(1+\frac{m}{N}\right) \land\\{}(\forall a, \operatorname{let} R:=\operatorname{E}\left(a\right)-\operatorname{log}\left(1+\frac{m}{N}\right)+a^{2}\frac{N^{-2}-(N+m)^{-2}}{6}, 0\le R\land R\le |a|^{4}\frac{N^{-4}-(N+m)^{-4}}{20})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailMoment.cauchy_corner_tail_first_squared_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here μ is Lebesgue measure on the real line and the operator acts on complex Lebesgue L². The existing signed tailKernel is 1/(a − i(u + v)) on (0, m) × (N, ∞), extended by zero. The witness family follows from `CauchyCornerTailContinuity.cauchy_corner_tail_regularizer_trace_norm` with the two shifts equal. The positive square has a trace-class witness because the kernel operator is Hilbert–Schmidt.

`NullConeGravity.integralKernelOp_trace_star_mul` at a countable Hilbert basis identifies the trace with the integral of the squared kernel modulus. The denominator has squared modulus (u + v)² + a². Equal magnitudes give identical integrands. For increasing magnitudes the difference is strictly positive on (0, m) × (N, N + 1), which has positive measure when m > 0. At m = 0 the rectangle is empty and the moment is zero for every shift.

Translate v by u in the inner integral of (u + v) raised to power −2, −4 or −6. The inner values are (N + u) raised to power −1, −3 or −5, divided by 1, 3 or 5, respectively. Integrating over the finite width gives the logarithm and the two endpoint differences in the statement. Writing h = u + v, the pointwise remainder after the quadratic term is a⁴/[h⁴(h² + a²)], between zero and |a|⁴/h⁶. Integrate these two bounds to obtain the uniform estimate.

This is the first squared spectral moment used in Omega Unification, Appendix H. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7669874056 https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7669882692

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailMoment.cauchy_corner_tail_first_squared_moment`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTailContinuity](CauchyCornerTailContinuity.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/IntegralKernelGram](../../Quantum/Analysis/Wigner/IntegralKernelGram.md)
