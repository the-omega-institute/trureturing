# The OEIS A082489 leading constant

## Abstract

The exact positive leading constant of the five-factor binomial sum OEIS A082489.

**Definition 1.1 (Five binomial factors).**

$$\operatorname{a}\left(n\right)=\sum_{k=0}^{n}\prod_{j=0}^{4}\operatorname{choose}\left(n+jk, k\right)$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA082489ExactConstant.a` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

The sum includes both endpoints for every natural n, including n = 0. The five upper arguments are n, n+k, n+2k, n+3k, and n+4k.

**Definition 1.2 (Growth polynomial).**

Lean statement: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.growthPolynomial`

*Formalization.* `D5/S3/AnalyticClosure/OeisA082489ExactConstant.growthPolynomial` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

P(d) = (d - 1)^5 - 3125 d^4.

**Definition 1.3 (Polynomial under the square root).**

Lean statement: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.constantPolynomial`

*Formalization.* `D5/S3/AnalyticClosure/OeisA082489ExactConstant.constantPolynomial` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

Q(d) = -72 d^4 + 225344 d^3 + 49360 d^2 + 561 d - 193.

**Definition 1.4 (Leading constant).**

$$\operatorname{C}\left(d\right)=\frac{\sqrt{\frac{\operatorname{Q}\left(d\right)}{\pi^{4}}}}{100}$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA082489ExactConstant.quotedConstant` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

The square root is the nonnegative real square root.

**Theorem 1.5 (Unique growth root and exact full limit).**

$$(\exists! d\in\mathbb{R}, 1<d \land \operatorname{P}\left(d\right)=0) \land (\forall d\in\mathbb{R}, (1<d \land \operatorname{P}\left(d\right)=0) \implies (0<\operatorname{C}\left(d\right) \land \lim_{n\to\infty, n\in\mathbb{N}}\frac{n^{2}\operatorname{a}\left(n\right)}{d^{n}}=\operatorname{C}\left(d\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/OeisA082489ExactConstant.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

There is exactly one real d > 1 with P(d) = 0. For every such d, C(d) is strictly positive and the displayed limit holds through the natural numbers. The sum is natural-valued and cast to the reals before multiplication and division in the limit.

Set x = (d-1)/(d+4) and u_j = 1+jx. The binomial masses use sample sizes n+jk and probabilities x/u_j. The five probability weights telescope to d raised to -n. In the central window |k-nx| <= n^(7/12), each mass has a uniform relative Gaussian estimate and the variance and exponent corrections tend to zero. Outside that window the first mass bounds the product. The Gaussian lattice sum gives the leading constant, and the growth equation identifies its positive square root branch.

## References

- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.a`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.constantPolynomial`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.growthPolynomial`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.quotedConstant`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.result`
- Dependency: [D5/S3/AnalyticClosure/BinomialLocalGaussian](BinomialLocalGaussian.md)
