# Distant-input Cauchy tail

## Abstract

A quadratic error bound for the first relative correction of a distant Cauchy tail.

**Theorem 1.1 (Full trace norm through the first relative correction).**

$$\begin{gathered}\operatorname{let} \mu:=\text{Lebesgue measure on }\mathbb{R},\\{}\forall a, m, N:\mathbb{R},\\{}\operatorname{let} \tau:=\frac{\sqrt{a^{2}+m^{2}}}{N},\\{}(0<a \land 0<m \land 0<N \land \tau\le\frac{1}{2})\implies\\{}\operatorname{let} \operatorname{K}\left(u, v\right):=\frac{\mathbf{1}_{(0, m) \times (N, \infty)}(u, v)}{a-i(u+v)},\\{}\exists h:\operatorname{MemLp}\left(K, 2, \mu \times \mu\right),\\{}\operatorname{let} T:=\operatorname{integralKernelOp}\left(\mu, K, h\right)\text{ on }L^{2}(\mathbb{R}, \mu, \mathbb{C}),\\{}\exists t:\operatorname{IsTraceClass}\left(T\right),\\{}|\frac{\operatorname{traceNorm}\left(T, t\right)}{\sqrt{\frac{m}{N}}}-(1-\frac{m}{6 \cdot N})|\le\frac{\frac{4}{3} \cdot (a^{2}+m^{2})}{N^{2}}\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailCorrection.cauchy_corner_far_tail_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The norm is the full sum of singular values.

Write z = u + ia. On the rectangle, approximate the kernel i/(v + z) by i/v − iz/v². The residual R satisfies R + zR/v = iz²/v³, with all kernels extended by zero. The supported multipliers on the output and input have operator norms with product at most τ. The trace ideal inequality therefore absorbs the residual term. The rank-one kernel iz²/v³ contributes at most √(m/N)τ²/√5 since the integral of v⁻⁶ is 1/(5N⁵). With τ at most one half, the residual divided by √(m/N) is bounded by τ².

For the rank-two approximation use the constant and iu output rows on (0, m). The input moments of v⁻², v⁻³ and v⁻⁴ are 1/N, 1/(2N²) and 1/(3N³). With r = m/N and b = a/N, the centered Gram trace is r(1 − r/2 + r²/9 + b²/3) and its determinant is r⁴/144. The squared normalized trace norm is 1 − r/3 + r²/9 + b²/3. Subtracting (1 − r/6)² leaves r²/12 + b²/3. The sum of the two nonnegative values before squaring is at least one, so the normalized rank-two discrepancy is at most τ²/3.

The identity in `CauchyCornerRectangle.cauchy_corner_half_line_convergence` identifies this tail integral operator with the positive half-line operator minus its input truncation at N. Equality of the integral operators gives equality in the trace class subtype, since witness proofs are irrelevant.

The closed-form expansion is developed in https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7651954674 and the formalization request is recorded at https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7651970365

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailCorrection.cauchy_corner_far_tail_correction`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerRectangle](CauchyCornerRectangle.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerThinCorrection](CauchyCornerThinCorrection.md)
