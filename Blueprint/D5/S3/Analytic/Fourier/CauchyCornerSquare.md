# The positive comparator for a Cauchy corner square

## Abstract

Positive shifted Carleman square and its exact trace norm.

**Definition 1.1 (Zero-extended shifted Carleman kernel).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCornerSquare.carlemanKernel`

*Formalization.* `D5/S3/Analytic/Fourier/CauchyCornerSquare.carlemanKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The kernel takes the real value 1/(a + u + v), viewed as a complex number, on (0, m) × (0, m) and vanishes outside this square.

**Theorem 1.2 (Positivity and trace norm of the shifted Carleman square).**

$$\forall a,m:\mathbb{R}, 0< a\implies 0\le m\implies \exists h:\operatorname{MemLp}\left(\operatorname{carlemanKernel}\left(a, m\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{carlemanKernel}\left(a, m\right), h\right)\right), (0\le \operatorname{integralKernelOp}\left(\mu, \operatorname{carlemanKernel}\left(a, m\right), h\right) \land \operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{carlemanKernel}\left(a, m\right), h\right), t\right) = \frac{1}{2} \cdot \operatorname{log}\left(1+\frac{2 \cdot m}{a}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerSquare.carleman_square_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here μ is Lebesgue measure on the real line. The witnesses certify square integrability for μ × μ and trace class for the integral operator on complex Lebesgue L². The formula uses its full trace norm and includes the empty square m = 0.

On positive times t and spatial inputs u in (0, m), use the real Laplace feature exp(−(a/2 + u)t). Extend it by zero on the full product space. The Gram identity gives the comparator as A* A for the feature operator A. Its trace is the squared feature energy. Integrating in time gives (a + 2u)⁻¹, whose integral over (0, m) gives the logarithm. Positivity identifies the full trace norm with the real part of the trace.

The positive comparator and its exact trace are in the square and compression subsection of https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerSquare.carlemanKernel`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerSquare.carleman_square_trace`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTrace](CauchyCornerTrace.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/LogRegularization](../../Quantum/Analysis/TraceClass/LogRegularization.md)
