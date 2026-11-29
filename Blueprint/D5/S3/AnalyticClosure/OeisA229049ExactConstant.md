# The OEIS A229049 leading constant

## Abstract

The exact leading constant for the six-factor binomial sum OEIS A229049.

**Definition 1.1 (a).**

$$\forall n \in \mathbb{N},\; \operatorname{a}\left(n\right) = \sum_{k=0}^{n}\prod_{j=0}^{5}\operatorname{Nat.choose}\left(n + j \cdot k, k\right)$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA229049ExactConstant.a` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A229049: exact leading constant conjecture*. URL: <https://oeis.org/A229049>.

*Commentary.*

The six upper arguments run from n to n+5k. The sum begins at k = 0 and includes k = n for every natural n.

**Definition 1.2 (growthPolynomial).**

$$\forall d \in \mathbb{R},\; \operatorname{growthPolynomial}\left(d\right) = (d - 1)^{6} - 46656 \cdot d^{5}$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA229049ExactConstant.growthPolynomial` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A229049: exact leading constant conjecture*. URL: <https://oeis.org/A229049>.

*Commentary.*

The growth equation in the OEIS entry is written in expanded form.

**Definition 1.3 (constantPolynomial).**

$$\forall r \in \mathbb{R},\; \operatorname{constantPolynomial}\left(r\right) = 231928233984 \cdot r^{12} - 43486543872 \cdot r^{10} - 43694161920 \cdot r^{8} + 8414167040 \cdot r^{6} + 1199808000 \cdot r^{4} + 521166720 \cdot r^{2} - 141420761$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA229049ExactConstant.constantPolynomial` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A229049: exact leading constant conjecture*. URL: <https://oeis.org/A229049>.

*Commentary.*

Le Duy Phuc specifies the positive root of this even polynomial.

**Theorem 1.4 (result).**

$$(\exists! d: \mathbb{R}, 1<d \land \operatorname{growthPolynomial}\left(d\right) = 0) \land (\exists! r: \mathbb{R}, 0<r \land \operatorname{constantPolynomial}\left(r\right) = 0) \land (\forall d \in \mathbb{R},\; \forall r \in \mathbb{R},\; 1<d \implies \operatorname{growthPolynomial}\left(d\right) = 0 \implies 0<r \implies \operatorname{constantPolynomial}\left(r\right) = 0 \implies \lim_{n\in\mathbb{N}, n\to\infty}\frac{(n: \mathbb{R})^{\frac{5}{2}} \cdot (\operatorname{a}\left(n\right): \mathbb{R})}{d^{n}} = \frac{r}{\pi^{\frac{5}{2}}})$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/OeisA229049ExactConstant.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a229049-exact-constant` (proved) by `D5/S3/AnalyticClosure/OeisA229049ExactConstant.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a229049-exact-constant","declaration_gid":"D5/S3/AnalyticClosure/OeisA229049ExactConstant.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Le Duy Phuc (2026). *OEIS A229049: exact leading constant conjecture*. URL: <https://oeis.org/A229049>.

*Commentary.*

The growth root d > 1 and the constant root r > 0 are each unique. The normalized sequence converges through all natural indices to r divided by pi to the power 5/2.

At x = (d-1)/(d+5), the six binomial probability weights at sample sizes n+jk and parameters x/(1+jx) telescope to the reciprocal of d to the power n. In the window |k-nx| at most n to the power 7/12, the moving binomial Gaussian estimates give a uniform relative estimate. The first mass bounds the product outside this window. Summing the central Gaussian gives the leading constant.

Writing u = 1/x, the square of the normalized root is u cubed times (u+5) squared divided by 192. Polynomial division by the reciprocal saddle equation verifies the exact root. The squared-root equation has no root at or above 1/3. On (0,1/3), the change of variable z = t/(3(1+t)) reduces uniqueness to a strictly increasing rational expression for t > 0.

## References

- Truth anchor: `D5/S3/AnalyticClosure/OeisA229049ExactConstant.a`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA229049ExactConstant.constantPolynomial`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA229049ExactConstant.growthPolynomial`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA229049ExactConstant.result`
- Dependency: [D5/S3/AnalyticClosure/BinomialLocalGaussian](BinomialLocalGaussian.md)
- Dependency: [D5/S3/AnalyticClosure/OeisA082489ExactConstant](OeisA082489ExactConstant.md)
