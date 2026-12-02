# The OEIS A082489 leading constant

## Abstract

The exact positive leading constant of the five-factor binomial sum OEIS A082489.

**Definition 1.1 (a).**

$$\forall n \in \mathbb{N},\; \operatorname{a}\left(n\right) = \sum_{k=0}^{n}\prod_{j=0}^{4}\operatorname{Nat.choose}\left(n + j \cdot k, k\right)$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA082489ExactConstant.a` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

The sum includes both endpoints for every natural n, including n = 0. The five upper arguments are n, n+k, n+2k, n+3k, and n+4k.

**Definition 1.2 (growthPolynomial).**

$$\forall d \in \mathbb{R},\; \operatorname{growthPolynomial}\left(d\right) = (d - 1)^{5} - 3125 \cdot d^{4}$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA082489ExactConstant.growthPolynomial` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

The OEIS entry writes the growth equation in expanded form.

**Definition 1.3 (constantPolynomial).**

$$\forall d \in \mathbb{R},\; \operatorname{constantPolynomial}\left(d\right) = -72 \cdot d^{4} + 225344 \cdot d^{3} + 49360 \cdot d^{2} + 561 \cdot d - 193$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA082489ExactConstant.constantPolynomial` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

The coefficients come from Le Duy Phuc's exact-constant conjecture.

**Definition 1.4 (quotedConstant).**

$$\forall d \in \mathbb{R},\; \operatorname{quotedConstant}\left(d\right) = \frac{\sqrt{\frac{\operatorname{constantPolynomial}\left(d\right)}{\pi^{4}}}}{100}$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA082489ExactConstant.quotedConstant` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

The square root is the nonnegative real square root.

**Theorem 1.5 (result).**

$$(\exists! d: \mathbb{R}, 1<d \land \operatorname{growthPolynomial}\left(d\right) = 0) \land (\forall d \in \mathbb{R},\; 1<d \implies \operatorname{growthPolynomial}\left(d\right) = 0 \implies (0<\operatorname{quotedConstant}\left(d\right) \land \lim_{n\in\mathbb{N}, n\to\infty}\frac{(n: \mathbb{R})^{2} \cdot (\operatorname{a}\left(n\right): \mathbb{R})}{d^{n}} = \operatorname{quotedConstant}\left(d\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/OeisA082489ExactConstant.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a082489-exact-constant` (proved) by `D5/S3/AnalyticClosure/OeisA082489ExactConstant.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a082489-exact-constant","declaration_gid":"D5/S3/AnalyticClosure/OeisA082489ExactConstant.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Le Duy Phuc (2026). *OEIS A082489: exact leading constant conjecture*. URL: <https://oeis.org/A082489>.

*Commentary.*

There is exactly one real d > 1 with growthPolynomial(d) = 0. For every such d, quotedConstant(d) is strictly positive and the limit holds through the natural numbers.

Set x = (d-1)/(d+4) and u_j = 1+jx. The binomial masses use sample sizes n+jk and probabilities x/u_j. The five probability weights telescope to d raised to -n. In the central window |k-nx| <= n^(7/12), each mass has a uniform relative Gaussian estimate and the variance and exponent corrections tend to zero. Outside that window the first mass bounds the product. The Gaussian lattice sum gives the leading constant, and the growth equation identifies its positive square root branch.

## References

- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.a`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.constantPolynomial`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.growthPolynomial`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.quotedConstant`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA082489ExactConstant.result`
- Dependency: [D5/S3/AnalyticClosure/BinomialLocalGaussian](BinomialLocalGaussian.md)
