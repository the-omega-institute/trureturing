# Rectangular Cauchy corners

## Abstract

Trace-norm comparison and half-line convergence for a Cauchy corner with fixed output.

**Theorem 1.1 (Signed logarithmic comparison).**

$$\forall a,m:\mathbb{R}, \forall J:\operatorname{Set}\left(\mathbb{R}\right), 0< a\implies 0\le m\implies \operatorname{MeasurableSet}\left(J\right)\implies \operatorname{Subset}\left(\operatorname{Ioo}\left(0, m\right), J\right)\implies \operatorname{Subset}\left(J, \operatorname{Ioi}\left(0\right)\right)\implies \exists h:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(a, m, J\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, J\right), h\right)\right), (-\sqrt{2}\le \operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, J\right), h\right), t\right)-\frac{1}{2} \cdot \operatorname{log}\left(1+\frac{2 \cdot m}{a}\right) \land \operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, J\right), h\right), t\right)-\frac{1}{2} \cdot \operatorname{log}\left(1+\frac{2 \cdot m}{a}\right)\le \sqrt{2}+\sqrt{\pi} \cdot \sqrt{\frac{m}{a+m}})$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerRectangle.cauchy_corner_rectangle_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All operators act on complex Lebesgue L² on the real line. The output interval is (0, m) and the input set J contains that interval. Both kernels use the reciprocal of a − i(u + v) on their supports and vanish elsewhere. μ denotes Lebesgue measure.

Right multiplication by the indicator of (0, m) gives the square operator and contracts the full trace norm. Splitting the input at m writes the rectangular operator as the square plus the tail on J ∩ (m, ∞). The endpoint has measure zero. The signed bounds combine the square comparison with the trace norm of that tail.

See the square and compression subsection of https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826

**Theorem 1.2 (Centered trace norm at unit regularizer).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCornerRectangle.cauchy_corner_unit_rectangle_centered_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerRectangle.cauchy_corner_unit_rectangle_centered_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lower logarithmic deviation is strictly positive at every positive short width. Let r ≥ 0 and take a measurable input set J between (0, r) and (0, ∞). The trace norm minus log(1 + 2r)/2 lies between zero and √2(1 − exp(−2)/2) + √π√(r/(1 + r)). The short square gives the lower bound and the remaining input contributes at most the tail bound.

**Theorem 1.3 (Half-line limit in trace norm).**

$$\forall a,m:\mathbb{R}, 0< a\implies 0\le m\implies \exists h:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(0\right)\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(0\right)\right), h\right)\right), \exists k:(\forall N:\mathbb{R}, \operatorname{MemLp}\left(\operatorname{cornerKernel}\left(a, m, N\right), 2, \mu\times \mu\right)), \exists u:(\forall N:\mathbb{R}, \operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, N\right), \operatorname{k}\left(N\right)\right)\right)), ((\forall N:\mathbb{R}, 0\le N\implies \exists d:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), 2, \mu\times \mu\right), (\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(0\right)\right), h\right)-\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, N\right), \operatorname{k}\left(N\right)\right)=\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), d\right) \land \operatorname{norm}\left(\operatorname{ofOperator}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(0\right)\right), h\right), t\right)-\operatorname{ofOperator}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, N\right), \operatorname{k}\left(N\right)\right), \operatorname{u}\left(N\right)\right)\right)\le \sqrt{\pi} \cdot \sqrt{\frac{m}{a+N}})) \land \operatorname{Tendsto}\left((N \mapsto \operatorname{ofOperator}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, N\right), \operatorname{k}\left(N\right)\right), \operatorname{u}\left(N\right)\right)), atTop, \operatorname{nhds}\left(\operatorname{ofOperator}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(0\right)\right), h\right), t\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerRectangle.cauchy_corner_half_line_convergence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the output interval (0, m). The finite input interval (0, N) and the tail (N, ∞) partition the positive half-line up to the null endpoint N. Their zero-extended operators therefore add to the half-line operator. ofOperator places each operator in the trace-class space with its full trace norm. The bound on the difference tends to zero as the real cutoff N tends to infinity. For m = 0 the output support is empty and the difference is zero.

See fixed-output truncation in the square and compression subsection of https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerRectangle.cauchy_corner_half_line_convergence`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerRectangle.cauchy_corner_rectangle_comparison`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerRectangle.cauchy_corner_unit_rectangle_centered_bounds`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerFinitePart](CauchyCornerFinitePart.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerSquareComparison](CauchyCornerSquareComparison.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTail](CauchyCornerTail.md)
