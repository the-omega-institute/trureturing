# Finite Cauchy hook coefficient

## Abstract

The signed two-by-two Cauchy hook Schur coefficient and its exceptional geometry.

**Theorem 1.1 (Factorization of the hook determinant and Schur coefficient).**

$$\forall (k: \mathbb{N}), 2 \le k \implies \forall (c: \mathbb{R}), \forall (h: \mathbb{R}), \forall (r: \mathbb{R}), 0 < h \implies h < c \implies 0 < \operatorname{variance}\left(k\right) \land \left(0 < \operatorname{momentGap}\left(k\right) \land \left(0 < \operatorname{pivot}\left(k, c, h\right) \land \left(\operatorname{det}\left(\operatorname{hookMatrix}\left(k, c, h\right)\right) = \operatorname{factoredDet}\left(k, c, \frac{h^{2}}{c^{2}}\right) \land \operatorname{coefficient}\left(k, c, h, r\right) = \frac{-r \cdot \operatorname{factoredDet}\left(k, c, \frac{h^{2}}{c^{2}}\right)}{\operatorname{pivot}\left(k, c, h\right)}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyPostCrossoverSchur.hook_schur_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inputs are the four closed forms for the functional on the hooks (1), (2), (1,1), and (2,1). The first value is the pivot C. The second and third enter with minus signs, and the fourth enters with a plus sign. The scalar Schur complement is the last entry minus the product of the two off-diagonal entries divided by C. The coefficient multiplies this difference by the negative of the leading-coefficient ratio.

Let H be the sum of the squares of the center and half-width, V the centered variance, Q the second-moment trace, and J the difference Q minus k times V. The determinant expansion cancels the C-squared terms. The identity Q² − V² = kJ reduces the remaining terms to a polynomial in the squared ratio of half-width to center. The factorization holds for each integer rank at least two and every positive half-width below the center. This is the finite calculation in equation (17). https://github.com/the-omega-institute/trureturing-books/issues/10420#issuecomment-7690670892

**Theorem 1.2 (A unique exceptional squared cut ratio).**

$$\forall (k: \mathbb{N}), 2 \le k \implies \exists z \in \mathbb{R},\; 0 < z < 1 \land \left((\forall (x: \mathbb{R}), 0 \le x \le 1 \implies (\operatorname{bracket}\left(k, x\right) = 0 \Leftrightarrow x = z) \land \left((\operatorname{bracket}\left(k, x\right) < 0 \Leftrightarrow x < z) \land (0 < \operatorname{bracket}\left(k, x\right) \Leftrightarrow z < x)\right)) \land (\forall (d: \mathbb{R}), \forall (m: \mathbb{R}), \forall (r: \mathbb{R}), 0 < d \implies 0 < m \implies 0 < r \implies \frac{\operatorname{halfWidth}\left(d, m\right)^{2}}{\operatorname{center}\left(d, m\right)^{2}} = (\frac{m}{2 \cdot d+m})^{2} \land \left((\operatorname{coefficient}\left(k, \operatorname{center}\left(d, m\right), \operatorname{halfWidth}\left(d, m\right), r\right) = 0 \Leftrightarrow (\frac{m}{2 \cdot d+m})^{2} = z) \land \left((0 < \operatorname{coefficient}\left(k, \operatorname{center}\left(d, m\right), \operatorname{halfWidth}\left(d, m\right), r\right) \Leftrightarrow (\frac{m}{2 \cdot d+m})^{2} < z) \land (\operatorname{coefficient}\left(k, \operatorname{center}\left(d, m\right), \operatorname{halfWidth}\left(d, m\right), r\right) < 0 \Leftrightarrow z < (\frac{m}{2 \cdot d+m})^{2})\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyPostCrossoverSchur.exceptional_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bracket polynomial is strictly increasing on the closed unit interval. Its endpoint values are −4 and 2V, and V is positive. Continuity therefore gives one zero in the open unit interval, with the sign determined by the side of the zero.

The center and half-width are those of the reciprocal interval with endpoints 1/(d+m) and 1/d for positive d and m. Their squared ratio is the square of m/(2d+m). The determinant's prefactor and the pivot are positive. A positive leading-coefficient ratio then makes the signed coefficient positive below the exceptional squared ratio and negative above it. https://github.com/the-omega-institute/trureturing-requests/issues/2076

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyPostCrossoverSchur.exceptional_geometry`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyPostCrossoverSchur.hook_schur_factorization`
