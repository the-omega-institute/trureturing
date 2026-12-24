# Joint thin-side Cauchy trace-norm estimates

## Abstract

Joint quartic estimates and uniform thin-side deficit for the full Cauchy trace norm.

**Theorem 1.1 (Quartic and mixed errors for finite sides).**

$$\begin{gathered}\operatorname{let} \mu:=\text{Lebesgue measure on }\mathbb{R},\\{}\forall r, s:\mathbb{R}, (0< r\le s \land r+s\le \frac{1}{2})\implies\\{}\operatorname{let} \operatorname{K}\left(u, v\right):=\frac{\mathbf{1}_{(0, r) \times (0, s)}(u, v)}{1-i(u+v)},\\{}\exists h:\operatorname{MemLp}\left(K, 2, \mu \times \mu\right),\\{}\operatorname{let} T:=\operatorname{integralKernelOp}\left(\mu, K, h\right)\text{ on }L^{2}(\mathbb{R}, \mu, \mathbb{C}),\\{}\exists t:\operatorname{IsTraceClass}\left(T\right),\\{}\operatorname{let} \delta:=r+s,\quad n:=\operatorname{traceNorm}\left(T, t\right),\quad E_{0}:=\sqrt{r \cdot \operatorname{arctan}\left(s\right)},\\{}(\operatorname{abs}\left(\frac{n}{E_{0}}-(1-\frac{r \cdot \delta}{6})\right)\le 2 \cdot \delta^{4} \land\\{}\operatorname{abs}\left(\frac{n}{E_{0}}-(1-\frac{r \cdot \delta}{6})\right)\le 7 \cdot r \cdot \delta^{3} \land\\{}\operatorname{abs}\left(\frac{n}{\sqrt{r \cdot s}}-(1-\frac{r^{2}+r \cdot s+s^{2}}{6})\right)\le 3 \cdot \delta^{4})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThinJoint.cauchy_corner_thin_joint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each side write q(u) = (1 − iu)⁻¹ and g(u) = u q(u)². The two rank-one kernels q(u)q(v) and −g(u)g(v) approximate the full operator. The residual is the original operator multiplied on each side by the square of the supported coordinate times q. Its trace norm is at most r²s²n by the trace-ideal inequality.

The exact two-row Gram formula uses the determinant of each pair (q, g). The scalar moment estimates give the quartic and mixed errors after division by E₀. Multiplication by √(arctan s / s) gives the second normalization. [Reviewed joint estimate](https://github.com/the-omega-institute/trureturing-books/issues/10078#issuecomment-7651671744).

**Theorem 1.2 (Uniform relative deficit).**

$$\begin{gathered}\operatorname{let} \mu:=\text{Lebesgue measure on }\mathbb{R},\\{}\forall r:\mathbb{R}, \forall J:\operatorname{Set}\left(\mathbb{R}\right), \forall \theta, \ell:\mathbb{R},\\{}0< r\le \frac{1}{19200}\implies\\{}((\exists s:\mathbb{R}, r\le s \land J=(0, s) \land \theta=\operatorname{arctan}\left(s\right) \land \ell=\operatorname{min}\left(s, 1\right)) \lor (J=(0, \infty) \land \theta=\frac{\pi}{2} \land \ell=1))\implies\\{}\operatorname{let} \operatorname{K}\left(u, v\right):=\frac{\mathbf{1}_{(0, r) \times J}(u, v)}{1-i(u+v)},\\{}\exists h:\operatorname{MemLp}\left(K, 2, \mu \times \mu\right),\\{}\operatorname{let} T:=\operatorname{integralKernelOp}\left(\mu, K, h\right)\text{ on }L^{2}(\mathbb{R}, \mu, \mathbb{C}),\\{}\exists t:\operatorname{IsTraceClass}\left(T\right),\\{}\frac{r \cdot \ell}{240}\le 1-\frac{\operatorname{traceNorm}\left(T, t\right)}{\sqrt{r \cdot \theta}}\le \frac{r \cdot \ell}{2}\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerThinJoint.cauchy_corner_thin_uniform_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When s ≤ 1/20, the mixed error is at most r(r + s)/12. The resulting deficit interval lies inside the uniform interval since s ≤ r + s ≤ 2s. When s > 1/20, r ≤ 1/19200 implies r ≤ ℓ/960, so the separated deficit theorem applies. Its half-line branch applies directly.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThinJoint.cauchy_corner_thin_joint`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerThinJoint.cauchy_corner_thin_uniform_deficit`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerThinSign](CauchyCornerThinSign.md)
