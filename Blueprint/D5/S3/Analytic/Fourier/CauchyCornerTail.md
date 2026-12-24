# Cauchy corners on measurable tails

## Abstract

Trace-norm bound for a Cauchy corner with an unbounded input tail.

**Definition 1.1 (Zero-extended Cauchy kernel).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCornerTail.tailKernel`

*Formalization.* `D5/S3/Analytic/Fourier/CauchyCornerTail.tailKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The kernel is the reciprocal of a − i(u + v) on (0, m) × J. It vanishes outside that set, including when m = 0 or J is empty.

**Theorem 1.2 (Trace-norm estimate for a measurable input tail).**

$$\forall a,m,N:\mathbb{R}, \forall J:\operatorname{Set}\left(\mathbb{R}\right), 0< a\implies 0\le m\implies 0\le N\implies \operatorname{MeasurableSet}\left(J\right)\implies J \subseteq \operatorname{Ioi}\left(N\right)\implies \exists h:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(a, m, J\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, J\right), h\right)\right), \operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, J\right), h\right), t\right) \le \sqrt{\pi} \cdot \sqrt{\frac{m}{a+N}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTail.cauchy_corner_tail_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here μ is Lebesgue measure on the real line. The witnesses certify square integrability for μ × μ and trace class for the integral operator on complex Lebesgue L². The bound is on its full trace norm and applies even when J is unbounded or has infinite measure.

On the support, the squared kernel modulus is bounded by the reciprocal of a² + v². For the factorization, split the rotated Laplace exponent at the input threshold N and assign the positive-time weights w^(−1/4) and w^(1/4) to the output and input factors. The weights cancel in the product integral, which recovers the exact Cauchy kernel. With ρ = 1/√2 and d = ρ(a + N), the Gamma integral at one half gives H = √π/√d. The squared factor energies are at most mH and H/(2ρ). The latter uses the integral over the whole spatial tail (N, ∞). The Hilbert–Schmidt product inequality gives the stated bound.

The rotated integral and the longer-side estimate come from https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTail.cauchy_corner_tail_trace`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTail.tailKernel`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTrace](CauchyCornerTrace.md)
