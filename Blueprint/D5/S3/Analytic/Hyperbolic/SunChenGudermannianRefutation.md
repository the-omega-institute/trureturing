# Sun–Chen Gudermannian Conjecture 5

## Abstract

The published Gudermannian upper bound fails at eight and beyond.

**Definition 1.1 (Gudermannian).**

$$\forall x: \mathbb{R}, \operatorname{gd}\left(x\right) = \int_{0}^{x} \frac{1}{\operatorname{cosh}\left(t\right)}\,dt$$

*Formalization.* `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.gd` (`✓ std3`).

*Citation.* Jun-Ling Sun and Chao-Ping Chen (2025). *Sharp Shafer-Fink, Lazarević and Cusa type inequalities for the Gudermannian and inverse Gudermannian functions*. DOI: [10.2298/AADM230809021S](https://doi.org/10.2298/AADM230809021S). URL: <https://pefmath.etf.bg.ac.rs/vol19num1/AADM-Vol19-No1-130-149.pdf>.

*Commentary.*

The integrand is the reciprocal of the real hyperbolic cosine. The source gives the same function as arctan(sinh x). The proof verifies this equality from its derivative and value at zero.

**Definition 1.2 (Rational-power expression).**

$$\forall x: \mathbb{R}, \operatorname{approximation}\left(x\right) = \frac{\frac{59}{35}\,x}{\frac{24}{35}+(1+\frac{47}{105}\,x^{2})^{\frac{59}{94}}}$$

*Formalization.* `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.approximation` (`✓ std3`).

*Citation.* Jun-Ling Sun and Chao-Ping Chen (2025). *Sharp Shafer-Fink, Lazarević and Cusa type inequalities for the Gudermannian and inverse Gudermannian functions*. DOI: [10.2298/AADM230809021S](https://doi.org/10.2298/AADM230809021S). URL: <https://pefmath.etf.bg.ac.rs/vol19num1/AADM-Vol19-No1-130-149.pdf>.

*Commentary.*

The exponent is the real number 59/94. The paper introduces this expression as a near-origin approximation in equation (17).

**Definition 1.3 (The published conjecture).**

$$claim \Leftrightarrow (\forall x: \mathbb{R}, 0 < x \Rightarrow \operatorname{gd}\left(x\right) < \operatorname{approximation}\left(x\right))$$

*Formalization.* `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.claim` (`✓ std3`).

*Citation.* Jun-Ling Sun and Chao-Ping Chen (2025). *Sharp Shafer-Fink, Lazarević and Cusa type inequalities for the Gudermannian and inverse Gudermannian functions*. DOI: [10.2298/AADM230809021S](https://doi.org/10.2298/AADM230809021S). URL: <https://pefmath.etf.bg.ac.rs/vol19num1/AADM-Vol19-No1-130-149.pdf>.

*Commentary.*

Conjecture 5, printed p. 136, states the strict upper bound for every positive real input.

**Theorem 1.4 (Refutation at eight).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/sun-chen-2025-gudermannian-conjecture-5` (refuted) by `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sun-chen-2025-gudermannian-conjecture-5","declaration_gid":"D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jun-Ling Sun and Chao-Ping Chen (2025). *Sharp Shafer-Fink, Lazarević and Cusa type inequalities for the Gudermannian and inverse Gudermannian functions*. DOI: [10.2298/AADM230809021S](https://doi.org/10.2298/AADM230809021S). URL: <https://pefmath.etf.bg.ac.rs/vol19num1/AADM-Vol19-No1-130-149.pdf>.

*Commentary.*

At eight, the proposed upper bound is strictly below 3/2 and the Gudermannian is strictly above 38/25. A rational integer-power comparison bounds the denominator, and bounds on the exponential and arctangent give the lower estimate.

The proof establishes the strict reverse throughout the real interval [8, ∞). The proposed upper bound decreases there, and the Gudermannian increases. The refutation uses this estimate at eight.

## References

- Truth anchor: `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.approximation`
- Truth anchor: `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.claim`
- Truth anchor: `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.gd`
- Truth anchor: `D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.result`
