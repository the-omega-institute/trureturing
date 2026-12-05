# A negative Gram form above the threshold

## Abstract

Baker's quartic kernel has a negative real Gram form when a > 1.

**Definition 1.1 (The quartic polynomial).**

$$\forall R \in Type,\; [\operatorname{CommRing}\left(R\right)] \forall a \in R,\; \forall x \in R,\; \forall y \in R,\; \operatorname{denominator}\left(a, x, y\right) = \operatorname{add}\left(\operatorname{add}\left(1, \operatorname{pow}\left(\operatorname{sub}\left(x, y\right), 2\right)\right), \operatorname{mul}\left(a, \operatorname{pow}\left(\operatorname{add}\left(\operatorname{pow}\left(x, 2\right), \operatorname{pow}\left(y, 2\right)\right), 2\right)\right)\right)$$

*Formalization.* `D5/S3/HilbertOperators/BakerQuarticGramNegativity.denominator` (`✓ std3`).

*Citation.* Charles E. Baker (2014). *On the Positive-Definiteness of an Anisotropic Operator*. DOI: [10.1007/s11117-015-0342-8](https://doi.org/10.1007/s11117-015-0342-8). URL: <https://arxiv.org/abs/1311.7094v2>.

*Commentary.*

The denominator in equation (1) at t = 2 is evaluated over a commutative ring so the same polynomial can be used on the real and complex axes.

**Definition 1.2 (The reciprocal of the denominator).**

$$\forall a \in Real,\; \forall x \in Real,\; \forall y \in Real,\; \operatorname{kernel}\left(a, x, y\right) = \operatorname{inv}\left(\operatorname{denominator}\left(a, x, y\right)\right)$$

*Formalization.* `D5/S3/HilbertOperators/BakerQuarticGramNegativity.kernel` (`✓ std3`).

*Citation.* Charles E. Baker (2014). *On the Positive-Definiteness of an Anisotropic Operator*. DOI: [10.1007/s11117-015-0342-8](https://doi.org/10.1007/s11117-015-0342-8). URL: <https://arxiv.org/abs/1311.7094v2>.

*Commentary.*

This reciprocal is the factor that is multiplied by 1/π in equation (1).

**Definition 1.3 (The normalized quartic kernel).**

$$\forall a \in Real,\; \forall x \in Real,\; \forall y \in Real,\; \operatorname{normalizedKernel}\left(a, x, y\right) = \operatorname{div}\left(\operatorname{kernel}\left(a, x, y\right), pi\right)$$

*Formalization.* `D5/S3/HilbertOperators/BakerQuarticGramNegativity.normalizedKernel` (`✓ std3`).

*Citation.* Charles E. Baker (2014). *On the Positive-Definiteness of an Anisotropic Operator*. DOI: [10.1007/s11117-015-0342-8](https://doi.org/10.1007/s11117-015-0342-8). URL: <https://arxiv.org/abs/1311.7094v2>.

*Commentary.*

Division by π gives the kernel of the operator considered in §4.4.

**Theorem 1.4 (A negative real Gram form).**

$$\forall a \in Real,\; 1 < a \implies \left(\exists n \in Type,\; \exists [\operatorname{Fintype}\left(n\right)], \exists x \in n \to Real,\; \exists u \in n \to Real,\; \sum_{i} \sum_{j} \operatorname{mul}\left(\operatorname{mul}\left(\operatorname{Apply}\left(u, i\right), \operatorname{normalizedKernel}\left(a, \operatorname{Apply}\left(x, i\right), \operatorname{Apply}\left(x, j\right)\right)\right), \operatorname{Apply}\left(u, j\right)\right) < 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/BakerQuarticGramNegativity.exists_negative_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Charles E. Baker (2014). *On the Positive-Definiteness of an Anisotropic Operator*. DOI: [10.1007/s11117-015-0342-8](https://doi.org/10.1007/s11117-015-0342-8). URL: <https://arxiv.org/abs/1311.7094v2>.

*Commentary.*

For every a > 1 there exist a finite index type, real sample points and real coefficients with strictly negative Gram form. A pole-free strip contains an imaginary two-point obstruction. Cauchy's formula and analytic uniqueness in a quotient by the closed span of real evaluation vectors rule out nonnegativity at all real sample points.

## References

- Truth anchor: `D5/S3/HilbertOperators/BakerQuarticGramNegativity.denominator`
- Truth anchor: `D5/S3/HilbertOperators/BakerQuarticGramNegativity.exists_negative_gram`
- Truth anchor: `D5/S3/HilbertOperators/BakerQuarticGramNegativity.kernel`
- Truth anchor: `D5/S3/HilbertOperators/BakerQuarticGramNegativity.normalizedKernel`
