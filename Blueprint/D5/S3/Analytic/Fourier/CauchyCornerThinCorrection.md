# First correction for a thin Cauchy corner

## Abstract

Uniform first relative correction for the full trace norm of a thin Cauchy corner.

**Theorem 1.1 (Squared full trace norm).**

$$\left\lVert F \right\rVert_{1}^{2}=\operatorname{Re}(\operatorname{tr}(G))+2\sqrt{\operatorname{Re}(\operatorname{det}(G))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.traceNorm_sq_two_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H be a complete complex Hilbert space. The two output vectors u are orthonormal and the two input vectors v are arbitrary. Write F for the sum of the rank-one maps x ↦ uⱼ⟨vⱼ,x⟩, and G for their input Gram matrix with entries ⟨vᵢ,vⱼ⟩.

The output isometry transports the positive square root of G to the absolute value of the adjoint of F. The full trace norm of F is the trace of that square root. The positive semidefinite matrix identity holds when the determinant is zero, including for zero input vectors. [Thin-side expansion](https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826).

**Theorem 1.2 (Uniform first relative correction).**

$$\forall r:\mathbb{R}, \forall J:\operatorname{Set}\left(\mathbb{R}\right), \forall q:\mathbb{R}, 0< r\implies r\le \frac{1}{2}\implies ((\exists s:\mathbb{R}, r\le s \land J=\operatorname{Ioo}\left(0, s\right) \land q=\operatorname{arctan}\left(s\right)) \lor (J=\operatorname{Ioi}\left(0\right) \land q=\frac{\pi}{2}))\implies \exists h:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(1, r, J\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(1, r, J\right), h\right)\right), \lvert \frac{\operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(1, r, J\right), h\right), t\right)}{\sqrt{r \cdot q}}-1-r \cdot \frac{-\operatorname{sin}\left(q\right)^{2}+\sqrt{\frac{q^{2}-\operatorname{sin}\left(q\right)^{2}}{3}}}{4 \cdot q}\rvert\le 4 \cdot r^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.cauchy_corner_thin_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On (0, r) × J the kernel is 1/(1 − i(x + y)), with zero extension to the complex Lebesgue L² space on the real line. The angle is arctan(s) for J = (0, s) with r ≤ s, and π/2 for the positive half-line.

The rank-two approximation uses the constant and linear terms of the kernel in x. Its normalized output rows are the constant and centered linear functions on (0, r). With conjugated input rows q and p, the moments are ‖q‖² = θ, ‖p‖² = (θ + sin θ cos θ)/2, and ⟨q,p⟩ = −sin² θ/2 − i‖p‖².

The moment determinant is (θ² − sin² θ)/4. The two-row trace formula and square-root linearization give the first-order coefficient. The trace-ideal remainder controls the difference between the truncation and the zero-extended Cauchy operator.

**Theorem 1.3 (Moments of the constant and linear kernel terms).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.cauchy_thin_book_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.cauchy_thin_book_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For J = (0,s) or the positive half-line, use q(y) = (1 − iy)⁻¹ and p(y) = iq(y)². Integrating |q|² gives the angle θ. Integrating |p|² gives D = (θ + sin θ cos θ)/2. The integral of the conjugate of q times p has real part −sin² θ/2 and imaginary part D. Both functions are square integrable on J, their conjugated product is integrable, and the Gram determinant is (θ² − sin² θ)/4.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.cauchy_corner_thin_correction`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.cauchy_thin_book_moments`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.traceNorm_sq_two_rows`
- Dependency: [D5/S0/Observation/MatrixTracePowerSum](../../../S0/Observation/MatrixTracePowerSum.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerThin](CauchyCornerThin.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Dilation](../../Quantum/Analysis/TraceClass/Dilation.md)
