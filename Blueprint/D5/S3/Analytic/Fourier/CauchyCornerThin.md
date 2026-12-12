# Leading trace norm of a thin Cauchy corner

## Abstract

Uniform leading estimate for the full trace norm of a normalized Cauchy corner.

**Theorem 1.1 (Uniform absolute and relative errors).**

$$\forall r:\mathbb{R}, \forall J:\operatorname{Set}\left(\mathbb{R}\right), \forall q:\mathbb{R}, 0\le r\implies r< 1\implies ((\exists s:\mathbb{R}, r\le s \land J=\operatorname{Ioo}\left(0, s\right) \land q=\operatorname{arctan}\left(s\right)) \lor (J=\operatorname{Ioi}\left(0\right) \land q=\frac{\pi}{2}))\implies \exists h:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(1, r, J\right), 2, \mu\times \mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(1, r, J\right), h\right)\right), (\lvert \operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(1, r, J\right), h\right), t\right)-\sqrt{r \cdot q}\rvert\le \frac{\sqrt{r \cdot q} \cdot r}{\sqrt{3} \cdot (1-r)} \land (0< r\implies \lvert \frac{\operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(1, r, J\right), h\right), t\right)}{\sqrt{r \cdot q}}-1\rvert\le \frac{r}{\sqrt{3} \cdot (1-r)}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThin.cauchy_corner_thin_leading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The operator acts on complex Lebesgue L² on the real line. The Cauchy kernel is 1/(1 − i(x + y)) on (0, r) times the input set J and is zero elsewhere. For a finite input interval (0, s) with r ≤ s the angular factor is arctan(s). For the positive half-line it is π/2. At r = 0 the absolute bound gives trace norm zero.

The leading rank-one kernel replaces the row dependence in the denominator by its value at x = 0. The exact resolvent identity expresses the difference by left and right multiplication, with norms bounded by r and 1. Applying the left multiplier to the leading term uses the row second moment r³/3. The trace ideal inequality then gives the absolute error, and division by the positive leading norm gives the relative bound for r > 0.

See the thin-side law in https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThin.cauchy_corner_thin_leading`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTail](CauchyCornerTail.md)
