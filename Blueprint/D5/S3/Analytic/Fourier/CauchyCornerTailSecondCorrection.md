# Distant-input Cauchy tail

## Abstract

A cubic error bound for the second relative correction of a distant Cauchy tail.

**Theorem 1.1 (Full trace norm through the second relative correction).**

$$\begin{gathered}\operatorname{let} \mu:=\text{Lebesgue measure on }\mathbb{R},\\{}\forall a, m, N:\mathbb{R},\\{}\operatorname{let} \tau:=\frac{\sqrt{a^{2}+m^{2}}}{N},\\{}(0<a \land 0<m \land 0<N \land \tau\le\frac{1}{8})\implies\\{}\operatorname{let} \operatorname{K}\left(u, v\right):=\frac{\mathbf{1}_{(0, m) \times (N, \infty)}(u, v)}{a-i(u+v)},\\{}\exists h:\operatorname{MemLp}\left(K, 2, \mu \times \mu\right),\\{}\operatorname{let} T:=\operatorname{integralKernelOp}\left(\mu, K, h\right)\text{ on }L^{2}(\mathbb{R}, \mu, \mathbb{C}),\\{}\exists t:\operatorname{IsTraceClass}\left(T\right),\\{}|\frac{\operatorname{traceNorm}\left(T, t\right)}{\sqrt{\frac{m}{N}}}-(1-\frac{m}{6 \cdot N}+\frac{\frac{3 \cdot m^{2}}{40}-\frac{a^{2}}{6}}{N^{2}})|\le5 \cdot \tau^{3}\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailSecondCorrection.cauchy_corner_far_tail_second_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The norm is the full sum of singular values.

On the supported rectangle write z = u + ia. Subtract the three separated terms i/v − iz/v² + iz²/v³. The residual satisfies R + zR/v = −iz³/v⁴, with the kernels extended by zero. The product of the supported multiplier norms is at most τ. The rank-one right-hand side and the trace ideal inequality give a normalized residual bound τ³/(1 − τ).

Use the Gram matrices of the original supported polynomial rows and the supported inverse powers. The normalized input moments are the signed unit-interval power moments. In the output variable use u = mt to obtain the exact moments of 1, rt + ib, and (rt + ib)² for r = m/N and b = a/N. Their Gram product has determinant (r³/2160)² and its second elementary invariant has the factor r²/144. The positive square root gives the full trace norm and relates its square to the first two singular-value sums.

The identity in `CauchyCornerRectangle.cauchy_corner_half_line_convergence` identifies this tail integral operator with the positive half-line operator minus its input truncation at N. Equality of the integral operators gives equality in the trace class subtype, since witness proofs are irrelevant.

The closed-form expansion is developed in https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7659966329 and the formalization request is recorded at https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7659976661

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailSecondCorrection.cauchy_corner_far_tail_second_correction`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTailCorrection](CauchyCornerTailCorrection.md)
