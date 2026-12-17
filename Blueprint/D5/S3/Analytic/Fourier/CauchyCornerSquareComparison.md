# The rotated comparison on a Cauchy corner square

## Abstract

Uniform trace-norm comparison for the equal-side Cauchy corner.

**Theorem 1.1 (Signed and logarithmic square comparisons).**

$$\forall a,m:\mathbb{R}, 0< a\implies 0\le m\implies \exists h:\operatorname{MemLp}\left(\operatorname{cornerKernel}\left(a, m, m\right), 2, \mu\times \mu\right), \exists k:\operatorname{MemLp}\left(\operatorname{carlemanKernel}\left(a, m\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, m\right), h\right)\right), \exists d:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, m\right), h\right)-\operatorname{smul}\left(i, \operatorname{integralKernelOp}\left(\mu, \operatorname{carlemanKernel}\left(a, m\right), k\right)\right)\right), (\operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, m\right), h\right)-\operatorname{smul}\left(i, \operatorname{integralKernelOp}\left(\mu, \operatorname{carlemanKernel}\left(a, m\right), k\right)\right), d\right)\le \sqrt{2} \land \Vert\operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, m\right), h\right), t\right)-\frac{1}{2} \cdot \operatorname{log}\left(1+\frac{2 \cdot m}{a}\right)\Vert\le \sqrt{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerSquareComparison.cauchy_corner_square_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Cauchy operator S and the shifted Carleman comparator B act on the same complex Lebesgue L² space. Their kernels vanish outside (0, m) × (0, m). Here μ denotes Lebesgue measure and i denotes the complex unit used in scalar multiplication.

The rotated Laplace representations for S and iB have the same spatial exponential. The modulus of the difference of their coefficients is bounded by 2ρat exp(−ρat), with ρ = 1/√2. Split the coefficient into two factors of equal modulus. The common squared feature integral is at most √2 because the spatial integral is bounded by 1/(2ρt). The composition formula and the Hilbert–Schmidt product inequality give the signed bound. The positive comparator trace formula and the reverse triangle inequality give the logarithmic bound.

The square comparison appears in the square and compression subsection of https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826

**Theorem 1.2 (Explicit improvement of the uniform square bound).**

$$\forall a,m:\mathbb{R}, 0< a\implies 0\le m\implies \exists h:\operatorname{MemLp}\left(\operatorname{cornerKernel}\left(a, m, m\right), 2, \mu\times \mu\right), \exists k:\operatorname{MemLp}\left(\operatorname{carlemanKernel}\left(a, m\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, m\right), h\right)\right), \exists d:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, m\right), h\right)-\operatorname{smul}\left(i, \operatorname{integralKernelOp}\left(\mu, \operatorname{carlemanKernel}\left(a, m\right), k\right)\right)\right), (\operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, m\right), h\right)-\operatorname{smul}\left(i, \operatorname{integralKernelOp}\left(\mu, \operatorname{carlemanKernel}\left(a, m\right), k\right)\right), d\right)\le \sqrt{2} \cdot (1-\frac{\operatorname{exp}\left(-2\right)}{2}) \land \Vert\operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{cornerKernel}\left(a, m, m\right), h\right), t\right)-\frac{1}{2} \cdot \operatorname{log}\left(1+\frac{2 \cdot m}{a}\right)\Vert\le \sqrt{2} \cdot (1-\frac{\operatorname{exp}\left(-2\right)}{2}) \land \sqrt{2} \cdot (1-\frac{\operatorname{exp}\left(-2\right)}{2})< \sqrt{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerSquareComparison.cauchy_corner_square_comparison_improved` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same squared feature energy controls both factors. For 0 < t ≤ 2/(ρa) it is bounded after spatial integration by a exp(−ρat), where ρ = 1/√2. For t > 2/(ρa), the triangle inequality bounds the coefficient by 2 exp(−ρat). Division by 2ρt on this tail improves the majorant there to (a/2) exp(−ρat). Integrating saves √2 exp(−2)/2.

The Hilbert–Schmidt product inequality gives the full trace-norm distance bound. The exact comparator norm and reverse triangle inequality give the absolute logarithmic error, including at m = 0.

The elementary estimate follows the upper-bound note for request https://github.com/the-omega-institute/trureturing-requests/issues/2022. The book proof gives the sine integral bound at https://github.com/the-omega-institute/trureturing-books/issues/10092#issuecomment-7647247132

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerSquareComparison.cauchy_corner_square_comparison`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerSquareComparison.cauchy_corner_square_comparison_improved`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerSquare](CauchyCornerSquare.md)
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernelLinearity](../../Quantum/Analysis/NullConeGravity/IntegralKernelLinearity.md)
