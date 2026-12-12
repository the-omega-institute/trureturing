# Rectangular Cauchy corners on the line

## Abstract

Trace norm of a rectangular Cauchy corner via rotated Laplace factors.

**Definition 1.1 (Zero-extended resolvent kernel).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCornerTrace.cornerKernel`

*Formalization.* `D5/S3/Analytic/Fourier/CauchyCornerTrace.cornerKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real a, L, and R, the kernel at (x, y) is the reciprocal of a − i(x + y) on (0, L) × (0, R) and zero elsewhere on the product of the two real lines.

**Theorem 1.2 (Trace-norm bound for the rectangular corner).**

$$\forall a,L,R:\mathbb{R}, 0< a\implies 0\le L\implies 0\le R\implies \exists h:\operatorname{MemLp}\left(\operatorname{cornerKernel}\left(a, L, R\right), 2, \mu \times \mu \right), \exists j:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu , \operatorname{cornerKernel}\left(a, L, R\right), h\right)\right), \operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu , \operatorname{cornerKernel}\left(a, L, R\right), h\right), j\right) \le \frac{1}{\sqrt{2}} \cdot \sqrt{\operatorname{log}\left(1+\frac{2 \cdot L}{a}\right) \cdot \operatorname{log}\left(1+\frac{2 \cdot R}{a}\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTrace.cauchy_corner_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here K is the zero-extended corner kernel and μ is Lebesgue measure. The witnesses certify square integrability on μ × μ and trace class of the native integral operator T on complex Lebesgue L². The trace norm is that of T with the indicated trace-class witness. Either length may be zero.

Write ζ = (1 + i)/√2 and α(x) = aζ/2 + conjugate(ζ)x. The operator factors through the same Lebesgue L² line using the kernels exp(−α(x)t) and ζ exp(−α(y)t) on the respective positive-time rectangles. The product integral gives the resolvent since α(x) + α(y) = ζ(a − i(x + y)). Integrating the squared factor modulus first over positive time gives 1/[(a + 2x)/√2]. Integration over each spatial interval gives its logarithmic energy. The Hilbert–Schmidt product inequality gives the trace bound.

For a = 1, the kernel is the Cauchy corner in distances to a true cell boundary in Appendix H, in the section Cauchy cuts and equal cells. https://github.com/the-omega-institute/trureturing-books/issues/10041#issuecomment-7639933522

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTrace.cauchy_corner_trace`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTrace.cornerKernel`
- Dependency: [D5/S3/Observer/HilbertGeometry/HilbertPathFundamentalTheorem](../../Observer/HilbertGeometry/HilbertPathFundamentalTheorem.md)
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernel/Composition](../../Quantum/Analysis/NullConeGravity/IntegralKernel/Composition.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/IdealNorm](../../Quantum/Analysis/TraceClass/IdealNorm.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/IntegralKernelGram](../../Quantum/Analysis/Wigner/IntegralKernelGram.md)
