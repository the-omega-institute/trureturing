# Centered approximation of the Cauchy tail

## Abstract

A finite-rank approximation bound for the zero-extended Cauchy tail in full trace norm.

**Theorem 1.1 (Cardinal rank and full trace-norm error).**

$$\begin{gathered}\forall a, m, N:\mathbb{R}, \forall k:\mathbb{N},\\{}(0<a \land 0<m \land 0<N)\implies\\{}\operatorname{let} S=N+\frac{m}{2}, q=\frac{m}{2 \cdot \sqrt{a^{2}+S^{2}}}, H=\sqrt{\frac{m}{a} \cdot \operatorname{arctan}\left(\frac{a}{S}\right)},\\{}\operatorname{let} K=\operatorname{tailKernel}\left(a, m, \operatorname{Ioi}\left(N\right)\right),\\{}q<1 \land \exists h:\operatorname{MemLp}\left(K, 2, \mu\times\mu\right),\\{}\operatorname{let} D=\operatorname{integralKernelOp}\left(\mu, K, h\right),\\{}\exists t:\operatorname{IsTraceClass}\left(D\right), \exists Q:\operatorname{TraceClass}\left(L^{2}(\mathbb{R},\mu,\mathbb{C})\right),\\{}\operatorname{rank}\left(Q\right)\le k \land \left\lVert D-Q \right\rVert_{1}\le\frac{H \cdot q^{k}}{\sqrt{2 \cdot k+1} \cdot (1-q)}\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerCenteredRank.cauchy_corner_centered_rank_approximation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Work on complex Lebesgue L² of the real line. The kernel K is 1/(a − i(u + v)) on (0, m) × (N, ∞) and zero elsewhere. The half-line convergence theorem in CauchyCornerRectangle identifies the corresponding trace-class operator D with the half-line operator minus its input truncation at N.

Write x = u − m/2 and z = v + m/2 + ia on the support. Sum the first k separated terms i(−x)ʲ z⁻ʲ⁻¹, extending each factor by zero. Each term has rank at most one, so their sum Q has cardinal rank at most k. The residual kernel R satisfies R + xR/z = i(−x)ᵏ z⁻ᵏ⁻¹. The product of the two supported multiplier norms is at most q.

The output moment is m(m/2)²ᵏ/(2k + 1). The inverse-square input integral is arctan(a/S)/a, and |z| is bounded below by √(a² + S²). The rank-one norm formula and trace ideal inequality give the bound for the full trace norm of D − Q, including k = 0. The bound is an upper bound on the best error at rank at most k.

[Reviewed proof](https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7662195562) and [formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7662200144).

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerCenteredRank.cauchy_corner_centered_rank_approximation`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerTailCorrection](CauchyCornerTailCorrection.md)
