# Strict ordered minors of the continued Cauchy tail

## Abstract

Strict ordered minors of the continued half-line Cauchy kernel.

**Theorem 1.1 (Strict positivity in every finite order).**

$$\forall (m,N,\delta: \mathbb{R}), 0< m\implies 0< N\implies 0\le \delta\implies \delta< N\implies \forall (k: \mathbb{N}), \forall (U,X: \operatorname{Fin}\left(k\right) \to \mathbb{R}), \operatorname{StrictMono}\left(U\right)\implies \operatorname{StrictMono}\left(X\right)\implies (\forall (i: \operatorname{Fin}\left(k\right)), 0< \operatorname{U}\left(i\right)< m)\implies (\forall (j: \operatorname{Fin}\left(k\right)), 0< \operatorname{X}\left(j\right)< m)\implies 0< \operatorname{det}\left([\int_{0}^{\infty} \frac{1}{(\operatorname{U}\left(i\right)+w+\delta) \cdot (2 \cdot N+\operatorname{X}\left(j\right)+w-\delta)} dw]_{i,j \in \operatorname{Fin}\left(k\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors.cauchy_corner_tail_ordered_minors_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matrix is indexed by Fin(k) on both axes, and its entry is the Lebesgue integral over w > 0. In the physical half-line composition, write v = N + w and continue the shift to a = i(N−δ), with δ real. Then u + v + ia = u + w + δ and x + v − ia = 2N + x + w − δ. The coordinate bounds are strict for both tuples. The boundary value δ = 0 is included, and at k = 0 the empty determinant is 1. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7674053114 https://github.com/the-omega-institute/trureturing-requests/issues/2053

Set Aᵢ = U(i) + δ and Cⱼ = 2N + X(j) − δ. Both arrays are positive and strictly increasing. For every pair of indices the integrand is bounded above by (w + min(Aᵢ, Cⱼ))⁻² on w > 0. This translated reciprocal square is integrable, including at δ = 0 since U(i) > 0.

Transpose the second finite Cauchy matrix so both determinants use the integration coordinates as columns. Expand both determinants on the full product of positive half-lines. Each term is absolutely integrable by the product of the one-coordinate bounds. Product integration sends the term indexed by σ and τ to the product of integrated entries at row σ(a) and column τ(a), with the two signs. Reindex a by i = τ(a). The resulting row permutation σ τ⁻¹ has sign equal to the product of the two signs. Summing over σ gives the integrated determinant for each τ, producing the factor k!. This proves the full-cube form of the classical continuous composition identity (Karlin, Lemma 0.1, equation (0.4), p. 34). https://www.ams.org/tran/1964-111-01/S0002-9947-1964-0168010-2/S0002-9947-1964-0168010-2.pdf#page=2

Apply the finite algebraic Cauchy determinant formula to the two factors. Their product has positive denominator and numerator V(A)V(C)V(W)², where V is the product of the differences at increasing pairs of indices. This gives nonnegativity on the full product domain, including coincident integration coordinates. On the box 2i + 1 < wᵢ < 2i + 2 for the zero-based indices i, W is strictly increasing, so the integrand is strictly positive. Every interval has length one, and the product box has mass one. Hence the integral is positive, and the factorial identity yields strict positivity of the integrated kernel minor. The theorem supplies the ordered-minor input to the source's exterior operator argument. https://github.com/the-omega-institute/trureturing/blob/a466eb97b730abe70c418674680c60dae7be5d1f/D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant.lean#L85

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors.cauchy_corner_tail_ordered_minors_pos`
- Dependency: [D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant](../../Arith/Lattices/HilbertSmith/CauchyDeterminant.md)
