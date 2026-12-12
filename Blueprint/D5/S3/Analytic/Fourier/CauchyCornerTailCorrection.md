# Distant-input Cauchy tail

## Abstract

A quadratic error bound for the first relative correction of a distant Cauchy tail.

**Theorem 1.1 (Full trace norm through the first relative correction).**

$$\forall a,m,N:\mathbb{R}, 0<a\implies 0<m\implies 0<N\implies \frac{\sqrt{a^{2}+m^{2}}}{N}\le\frac{1}{2}\implies \exists h:\operatorname{MemLp}\left(\operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), 2, \mu\times\mu\right), \exists t:\operatorname{IsTraceClass}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), h\right)\right), \operatorname{abs}\left(\frac{\operatorname{traceNorm}\left(\operatorname{integralKernelOp}\left(\mu, \operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right), h\right), t\right)}{\sqrt{\frac{m}{N}}}-(1-\frac{m}{6 \cdot N})\right)\le\frac{4}{3} \cdot \frac{a^{2}+m^{2}}{N^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailCorrection.cauchy_corner_far_tail_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The measure μ is Lebesgue measure on the real line. The kernel K is the reciprocal of a − i(u + v) on the open rectangle (0, m) × (N, ∞) and is zero elsewhere. The witnesses h and t certify its square integrability and trace class for its integral operator on complex Lebesgue L². The norm is the full sum of singular values.

Write z = u + ia and τ = √(a² + m²)/N. On the rectangle, approximate the kernel i/(v + z) by i/v − iz/v². The residual R satisfies R + zR/v = iz²/v³, with all kernels extended by zero. The supported multipliers on the output and input have operator norms with product at most τ. The trace ideal inequality therefore absorbs the residual term. The rank-one kernel iz²/v³ contributes at most √(m/N)τ²/√5 since the integral of v⁻⁶ is 1/(5N⁵). With τ at most one half, the residual divided by √(m/N) is bounded by τ².

For the rank-two approximation use the constant and iu output rows on (0, m). The input moments of v⁻², v⁻³ and v⁻⁴ are 1/N, 1/(2N²) and 1/(3N³). With r = m/N and b = a/N, the centered Gram trace is r(1 − r/2 + r²/9 + b²/3) and its determinant is r⁴/144. The squared normalized trace norm is 1 − r/3 + r²/9 + b²/3. Subtracting (1 − r/6)² leaves r²/12 + b²/3. The sum of the two nonnegative values before squaring is at least one, so the normalized rank-two discrepancy is at most τ²/3.

The exact half-line convergence identity identifies this tail integral operator with the positive half-line operator minus its input truncation at N. Equality of the integral operators gives equality in the trace class subtype, since witness proofs are irrelevant.

The closed-form expansion is developed in https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7651954674 and the formalization request is recorded at https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7651970365

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailCorrection.cauchy_corner_far_tail_correction`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerRectangle](CauchyCornerRectangle.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerThinCorrection](CauchyCornerThinCorrection.md)
