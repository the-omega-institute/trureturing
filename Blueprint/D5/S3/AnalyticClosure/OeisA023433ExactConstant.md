# The OEIS A023433 leading constant

## Abstract

The exact leading constant of the generalized Catalan sequence OEIS A023433.

**Definition 1.1 (linearFactor).**

$$\forall R: Type, [\operatorname{Ring}\left(R\right)], \forall z \in R,\; \operatorname{linearFactor}\left(z\right) = 1 - z + z^{3} + z^{4}$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA023433ExactConstant.linearFactor` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A023433: exact leading constant conjecture*. URL: <https://oeis.org/A023433>.

*Commentary.*

The linear term in the quadratic has coefficient minus this polynomial.

**Definition 1.2 (growthPolynomial).**

$$\forall d \in \mathbb{R},\; \operatorname{growthPolynomial}\left(d\right) = d^{5} - 2 \cdot d^{4} + d^{3} - d^{2} - 2 \cdot d - 1$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA023433ExactConstant.growthPolynomial` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A023433: exact leading constant conjecture*. URL: <https://oeis.org/A023433>.

*Commentary.*

The growth equation uses the reciprocal of the smallest positive discriminant zero.

**Definition 1.3 (quotedConstant).**

$$\forall d \in \mathbb{R},\; \operatorname{quotedConstant}\left(d\right) = \frac{\sqrt{\frac{d^{4} - 2 \cdot d^{3} + 5 \cdot d^{2} + d}{\pi}}}{2}$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA023433ExactConstant.quotedConstant` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A023433: exact leading constant conjecture*. URL: <https://oeis.org/A023433>.

*Commentary.*

The square root is real and nonnegative.

**Definition 1.4 (generatingFunction).**

$$generatingFunction = \frac{1}{\operatorname{linearFactor}\left(X\right)} \cdot \operatorname{catalanSeries}\left(\frac{X^{3}}{\operatorname{linearFactor}\left(X\right)^{2}}\right)$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA023433ExactConstant.generatingFunction` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A023433: exact leading constant conjecture*. URL: <https://oeis.org/A023433>.

*Commentary.*

The inverse is a formal power series because the linear factor has constant coefficient one. The Catalan series in the formula has real coefficients.

**Definition 1.5 (a).**

$$\forall n \in \mathbb{N},\; \operatorname{a}\left(n\right) = [X^{n}]generatingFunction$$

*Formalization.* `D5/S3/AnalyticClosure/OeisA023433ExactConstant.a` (`✓ std3`).

*Citation.* Le Duy Phuc (2026). *OEIS A023433: exact leading constant conjecture*. URL: <https://oeis.org/A023433>.

*Commentary.*

The coefficient index starts at zero as in the OEIS offset.

**Theorem 1.6 (result).**

$$(X^{3} \cdot generatingFunction^{2} - \operatorname{linearFactor}\left(X\right) \cdot generatingFunction + 1 = 0) \land (\forall A \in \operatorname{PowerSeries}\left(\mathbb{R}\right),\; X^{3} \cdot A^{2} - \operatorname{linearFactor}\left(X\right) \cdot A + 1 = 0 \implies A = generatingFunction) \land (\exists! d: \mathbb{R}, 2<d \land \operatorname{growthPolynomial}\left(d\right) = 0) \land (\forall d \in \mathbb{R},\; 2<d \implies \operatorname{growthPolynomial}\left(d\right) = 0 \implies (0<\operatorname{quotedConstant}\left(d\right) \land \lim_{n\in\mathbb{N}, n\to\infty}\frac{(n: \mathbb{R})^{\frac{3}{2}} \cdot \operatorname{a}\left(n\right)}{d^{n}} = \operatorname{quotedConstant}\left(d\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/OeisA023433ExactConstant.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a023433-exact-constant` (proved) by `D5/S3/AnalyticClosure/OeisA023433ExactConstant.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a023433-exact-constant","declaration_gid":"D5/S3/AnalyticClosure/OeisA023433ExactConstant.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Le Duy Phuc (2026). *OEIS A023433: exact leading constant conjecture*. URL: <https://oeis.org/A023433>.

*Commentary.*

The quadratic equation has a unique real formal power series solution. There is a unique growth root above 2, and the normalized coefficients tend to the quoted positive constant at that root.

The discriminant has one simple zero in its first closed disk of vanishing. Removing its linear factor leaves a zero-free function on a larger disk. The square root of that function has exponentially bounded coefficients. Stirling's limit for the Catalan coefficients and dominated convergence transfer the square-root asymptotic through convolution. The coefficient shift by three and the growth polynomial determine the amplitude.

## References

- Truth anchor: `D5/S3/AnalyticClosure/OeisA023433ExactConstant.a`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA023433ExactConstant.generatingFunction`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA023433ExactConstant.growthPolynomial`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA023433ExactConstant.linearFactor`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA023433ExactConstant.quotedConstant`
- Truth anchor: `D5/S3/AnalyticClosure/OeisA023433ExactConstant.result`
