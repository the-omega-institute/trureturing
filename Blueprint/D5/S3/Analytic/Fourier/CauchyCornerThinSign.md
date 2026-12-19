# Relative trace-norm deficit of a thin Cauchy corner

## Abstract

Sign of the first relative correction and relative trace-norm deficit for a thin Cauchy corner.

**Theorem 1.1 (Magnitude of the negative correction).**

$$0< \theta \le \frac{\pi}{2}\implies \frac{\theta}{60}\le \frac{\operatorname{sin}\left(\theta\right)^{2}-\sqrt{\frac{\theta^{2}-\operatorname{sin}\left(\theta\right)^{2}}{3}}}{4 \cdot \theta} \le \frac{\theta}{4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThinSign.cauchy_corner_thin_coefficient_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first relative trace-norm coefficient is −B(θ). The cubic lower bound for sine and sin θ ≤ θ give θ² − sin² θ ≤ θ⁴/3, so the square-root term is at most θ²/3. The sine chord and π² ≤ 10 give sin² θ ≥ 2θ²/5. Together these bounds give a numerator of at least θ²/15. For the upper bound, use sin² θ ≤ θ² and nonnegativity of the square root. [Analytic sign and thin-side expansion](https://github.com/the-omega-institute/trureturing-books/issues/10078#issuecomment-7645398868).

**Theorem 1.2 (Deficit for the full trace norm).**

$$\forall r:\mathbb{R}, \forall J:\operatorname{Set}\left(\mathbb{R}\right), \forall \theta, \ell:\mathbb{R}, 0< r\implies r\le \frac{\ell}{960}\implies ((\exists s:\mathbb{R}, r\le s \land J=\operatorname{Ioo}\left(0, s\right) \land \theta=\operatorname{arctan}\left(s\right) \land \ell=\operatorname{min}\left(s, 1\right)) \lor (J=\operatorname{Ioi}\left(0\right) \land \theta=\frac{\pi}{2} \land \ell=1))\implies \exists h:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(1, r, J\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(1, r, J\right), h\right)\right), \frac{r \cdot \ell}{240}\le 1-\frac{\operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(1, r, J\right), h\right), t\right)}{\sqrt{r \cdot \theta}} \le \frac{r \cdot \ell}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThinSign.cauchy_corner_thin_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel is 1/(1 − i(u + v)) on (0, r) × J. Its zero extension acts on complex Lebesgue L² of the real line. The square-integrability witness h defines the integral operator and t witnesses that the operator is trace class.

For a finite longer width, the derivative of arctan is at least 1/2 on [0, ℓ], so ℓ/2 ≤ θ. The bounds arctan s ≤ s and arctan s ≤ π/2 give θ ≤ 8ℓ/5. The same angle bounds hold for the half-line. Consequently B(θ) lies between ℓ/120 and 2ℓ/5.

The uniform first correction places the deficit within 4r² of rB(θ). The width condition makes 4r² at most rℓ/240, yielding the stated two-sided estimate and strict positivity. Joint estimates for comparable short sides require a separate bound.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThinSign.cauchy_corner_thin_coefficient_bounds`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThinSign.cauchy_corner_thin_deficit`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerThinCorrection](CauchyCornerThinCorrection.md)
