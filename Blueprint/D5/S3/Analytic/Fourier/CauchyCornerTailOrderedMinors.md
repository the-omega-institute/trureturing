# Vandermonde factorization of half-line Cauchy minors

## Abstract

Vandermonde factorization of the continued half-line Cauchy kernel minors.

**Theorem 1.1 (Exact factorization in every finite order).**

$$\forall (k: \mathbb{N}), \forall (A,C: \operatorname{Fin}\left(k\right) \to \mathbb{R}), (\forall (i: \operatorname{Fin}\left(k\right)), 0< \operatorname{A}\left(i\right))\implies (\forall (j: \operatorname{Fin}\left(k\right)), 0< \operatorname{C}\left(j\right))\implies (0< \operatorname{J}\left(A, C\right) \land \operatorname{det}\left([\int_{0}^{\infty} \frac{1}{(\operatorname{A}\left(i\right)+w) \cdot (\operatorname{C}\left(j\right)+w)} dw]_{i,j \in \operatorname{Fin}\left(k\right)}\right) = \operatorname{V}\left(A\right) \cdot \operatorname{V}\left(C\right) \cdot \operatorname{J}\left(A, C\right)),\quad\text{where} \operatorname{J}\left(A, C\right) = \frac{1}{k!} \int_{(0,\infty)^{k}} \frac{\operatorname{V}\left(W\right)^{2}}{\prod_{i,j\in\operatorname{Fin}\left(k\right)} (\operatorname{A}\left(i\right)+\operatorname{W}\left(j\right)) \cdot (\operatorname{C}\left(i\right)+\operatorname{W}\left(j\right))} dW$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors.cauchy_corner_tail_minor_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entries are Lebesgue integrals over w > 0. Here V(Y) is orderedDifferences, the product of Y(j) − Y(i) over i < j. The determinant has the same sign as V(A)V(C) in every ordering, so it is positive exactly when V(A)V(C) > 0. A repeated offset in either array makes the determinant zero. At k = 0 the empty determinant and the coefficient J are both 1.

For each entry the positive offsets bound the integrand above by (w + min(Aᵢ, Cⱼ))⁻², which is integrable on the half-line. A zero offset produces a pole at the lower endpoint, and a negative offset produces a pole inside the integration domain. The other reciprocal factor has a finite nonzero limit at a simple pole. The absolute integrand therefore grows like the reciprocal distance to the pole, or the inverse square of that distance for coincident poles. Both bounds give divergent local integrals.

For the physical half-line composition, write v = N + w and set a = i(N−δ), with δ real and i the imaginary unit. Then u + v + ia = u + w + δ and x + v − ia = 2N + x + w − δ. For strictly increasing arrays U and X, substitute Aᵢ = U(i) + δ and Cⱼ = 2N + X(j) − δ. These shifts preserve strict increase, so both Vandermonde factors are positive. Whenever both shifted arrays are positive, the physical minor satisfies

$$
0< \operatorname{det}\left([\int_{0}^{\infty} \frac{1}{(\operatorname{U}\left(i\right)+w+\delta) \cdot (2 \cdot N+\operatorname{X}\left(j\right)+w-\delta)} dw]_{i,j \in \operatorname{Fin}\left(k\right)}\right)
$$

In the source geometry, m,N > 0, 0 ≤ δ < N and all coordinates lie in (0,m). More generally, if N > 0, 0 ≤ δ ≤ N, U(i) > 0 and X(j) ≥ 0, then Aᵢ ≥ U(i) > 0 and Cⱼ ≥ N > 0. This covers δ = 0, the first column X₁ = 0 when k ≥ 1, and the center δ = N, including X₁ = 0 at the center. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7674053114 https://github.com/the-omega-institute/trureturing-requests/issues/2053#issuecomment-7675609700

Transpose the second finite Cauchy matrix so both determinants use the integration coordinates as columns. Expand both determinants on the full product of positive half-lines. Each term is absolutely integrable by the product of the one-coordinate bounds. Product integration sends the term indexed by σ and τ to the product of integrated entries at row σ(a) and column τ(a), with the two signs. Reindex a by i = τ(a). The resulting row permutation σ τ⁻¹ has sign equal to the product of the two signs. Summing over σ gives the integrated determinant for each τ, producing the factor k!. This proves the full-cube form of the classical continuous composition identity (Karlin, Lemma 0.1, equation (0.4), p. 34). https://www.ams.org/tran/1964-111-01/S0002-9947-1964-0168010-2/S0002-9947-1964-0168010-2.pdf#page=2

Apply the finite Cauchy determinant formula to both factors to extract the constant V(A)V(C). The remaining integrand is nonnegative even when W has coincident coordinates. To bound it, take both reference arrays equal to (i + 1)ε with zero-based i, where ε is obtained by taking the minimum of 1 and all offsets, then dividing by k + 1. The reference offsets are positive, strictly increasing and no larger than the original offsets. Their smaller denominator gives an integrable majorant by the composition formula, since the reference Vandermonde product is positive. This comparison also proves absolute integrability when the original offsets repeat. https://github.com/the-omega-institute/trureturing/blob/a466eb97b730abe70c418674680c60dae7be5d1f/D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant.lean#L85

On the box 2i + 1 < wᵢ < 2i + 2 the coordinates W are strictly increasing and the reduced integrand is strictly positive. The box has mass one, so its contribution to the normalized integral is strictly positive. Integrating the product formula and dividing by k! gives the determinant identity.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors.cauchy_corner_tail_minor_factorization`
- Dependency: [D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant](../../Arith/Lattices/HilbertSmith/CauchyDeterminant.md)
