# A parameter rectangle for Smolić's auxiliary inequality

## Abstract

Smolić's auxiliary function is nonnegative on the real half-line throughout an explicit parameter rectangle, with zeros exactly at zero and pi.

**Definition 1.1 (The auxiliary function).**

$$\operatorname{eta}\left(p, q, x\right) = \operatorname{cos}\left(x\right)-1+2(\frac{x}{\pi})^{p}+\frac{2p}{\pi}(\frac{x}{\pi})^{q}\operatorname{sin}\left(x\right)$$

*Formalization.* `D5/S3/Analytic/SmolicParameterRange.eta` (`✓ std3`).

*Citation.* Ivica Smolić (2026). *Spectral measures and sharpness of quantum speed limits*. DOI: [10.48550/arXiv.2611.05462](https://doi.org/10.48550/arXiv.2611.05462). URL: <https://arxiv.org/abs/2611.05462v1>.

*Commentary.*

Section 7 of arXiv:2611.05462v1 gives this formula. For real exponents the theorem uses its common nonnegative real half-line. The term with exponent q is multiplied by sin(x), so its value at zero is zero also when q = 0.

**Theorem 1.2 (Nonnegativity and the exact zero set).**

$$\forall p,q,x:\mathbb{R}, \frac{3}{4} \le p \land p \le \frac{5}{4} \land 0 \le q \land q \le \frac{1}{4} \land 0 \le x \implies 0 \le \operatorname{eta}\left(p, q, x\right) \land (\operatorname{eta}\left(p, q, x\right) = 0 \iff (x = 0 \lor x = \pi))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SmolicParameterRange.nonneg_and_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivica Smolić (2026). *Spectral measures and sharpness of quantum speed limits*. DOI: [10.48550/arXiv.2611.05462](https://doi.org/10.48550/arXiv.2611.05462). URL: <https://arxiv.org/abs/2611.05462v1>.

*Commentary.*

Theorem A.4 proves the q = 0 specialization for p > 0 on the half-line. Theorem A.3 treats (p,q) = (2,1) on the whole real line. The displayed rectangle includes its four edges and gives the positive-area open rectangle (3/4,5/4) × (0,1/4) for the conjecture in §7.

Write y = x/π and N = 1 − cos(x). On 0 < x < 2π, divide y^p + (p/π)y^q sin(x) by N. The sign of its derivative is the sign of p[1 − y^(1+q−p)(1 − q sin(x)/x)] − x sin(x)/N. Half-angle bounds put x sin(x)/N above 2(1−y) to the left of π and below it to the right. The complementary power estimate uses 1+q−p ≤ 1, the nonnegative factor 1−q sin(x)/x, and |sin(x)| ≤ |x−π| on the first period. Since p(1+q) < 2, the quotient decreases to 1/2 at π and increases afterwards.

For x ≥ 2π, factor y^q out of the two powered terms. Here y^q ≥ 1, y^(p−q) ≥ √y > 7/5, and p/π < 2/5. The result is strict positivity by the lower bounds −1 for sine and cosine. Evaluating the original formula at 0 and π proves both zeros. The maximal parameter range remains open.

## References

- Truth anchor: `D5/S3/Analytic/SmolicParameterRange.eta`
- Truth anchor: `D5/S3/Analytic/SmolicParameterRange.nonneg_and_zero_iff`
