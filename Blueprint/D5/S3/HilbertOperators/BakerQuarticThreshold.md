# The exact threshold for Baker's quartic integral operator

## Abstract

Baker's normalized quartic integral operator has spectral threshold one.

**Definition 1.1 (Complex Lebesgue L²).**

$$L2RealLine = \operatorname{Lp}\left(Complex, 2, \operatorname{volume}\left(Real\right)\right)$$

*Formalization.* `D5/S3/HilbertOperators/BakerQuarticThreshold.L2RealLine` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier is complex L² on the real line with Lebesgue measure.

**Definition 1.2 (The integral equation almost everywhere).**

$$\forall a \in Real,\; \forall T \in \operatorname{CLM}\left(Complex, L2RealLine, L2RealLine\right),\; \operatorname{RealizesIntegral}\left(a, T\right) \Leftrightarrow \forall f \in L2RealLine,\; \operatorname{EventuallyEq}\left(\operatorname{ae}\left(\operatorname{volume}\left(Real\right)\right), \operatorname{CoeFun}\left(\operatorname{Apply}\left(T, f\right)\right), \lambda x \mapsto \int \operatorname{mul}\left(\operatorname{ofReal}\left(\operatorname{normalizedKernel}\left(a, x, y\right)\right), \operatorname{Apply}\left(f, y\right)\right) dy\right)$$

*Formalization.* `D5/S3/HilbertOperators/BakerQuarticThreshold.RealizesIntegral` (`✓ std3`).

*Citation.* Charles E. Baker (2014). *On the Positive-Definiteness of an Anisotropic Operator*. DOI: [10.1007/s11117-015-0342-8](https://doi.org/10.1007/s11117-015-0342-8). URL: <https://arxiv.org/abs/1311.7094v2>.

*Commentary.*

Every input is mapped to the almost-everywhere class given by the integral in equation (1) at t = 2. The normalized kernel includes the factor 1/π.

**Definition 1.3 (The exact operator threshold).**

$$claim \Leftrightarrow \left(\forall a \in Real,\; 0 < a \implies \left(\forall f \in L2RealLine,\; \forall x \in Real,\; \operatorname{Integrable}\left(\lambda y \mapsto \operatorname{mul}\left(\operatorname{ofReal}\left(\operatorname{normalizedKernel}\left(a, x, y\right)\right), \operatorname{Apply}\left(f, y\right)\right), \operatorname{volume}\left(Real\right)\right)\right) \land \exists T \in \operatorname{CLM}\left(Complex, L2RealLine, L2RealLine\right),\; \operatorname{RealizesIntegral}\left(a, T\right) \land \operatorname{IsCompactOperator}\left(T\right) \land \operatorname{IsSelfAdjoint}\left(T\right) \land \left(\forall U \in \operatorname{CLM}\left(Complex, L2RealLine, L2RealLine\right),\; \operatorname{RealizesIntegral}\left(a, U\right) \implies U = T\right) \land \left(\operatorname{IsPositive}\left(T\right) \Leftrightarrow a \leq 1\right) \land \left(\left(\exists lambda \in Real,\; lambda < 0 \land \exists f \in L2RealLine,\; \neg\left(f = 0\right) \land \operatorname{Apply}\left(T, f\right) = \operatorname{smul}\left(\operatorname{ofReal}\left(lambda\right), f\right)\right) \Leftrightarrow 1 < a\right)\right)$$

*Formalization.* `D5/S3/HilbertOperators/BakerQuarticThreshold.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Charles E. Baker (2014). *On the Positive-Definiteness of an Anisotropic Operator*. DOI: [10.1007/s11117-015-0342-8](https://doi.org/10.1007/s11117-015-0342-8). URL: <https://arxiv.org/abs/1311.7094v2>.

*Commentary.*

Baker, arXiv v2, p. 13, §4.4. "Open Problem. Determine whether or not Kₜ,ₐ admits a negative eigenvalue for t = 2 and 0 < a ≤ 12 =: a₀(2)." The claim gives the answer on the full positive parameter line and specifies existence and uniqueness of the compact self-adjoint realization with the normalized integral action. The integrand is Lebesgue integrable at each real x for each L² input.

**Theorem 1.4 (The spectral threshold is one).**

$$claim$$

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/BakerQuarticThreshold.result` (`✓ std3`). ∎

*Resolves.* `Problems/baker-2014-quartic-operator-threshold` (proved) by `D5/S3/HilbertOperators/BakerQuarticThreshold.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"baker-2014-quartic-operator-threshold","declaration_gid":"D5/S3/HilbertOperators/BakerQuarticThreshold.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Charles E. Baker (2014). *On the Positive-Definiteness of an Anisotropic Operator*. DOI: [10.1007/s11117-015-0342-8](https://doi.org/10.1007/s11117-015-0342-8). URL: <https://arxiv.org/abs/1311.7094v2>.

*Commentary.*

On Baker's interval the operator has no negative eigenvalue on (0, 1] and has a strictly negative eigenvalue with a nonzero eigenvector on (1, 12]. The positive half follows from the quartic factorization, Schur products and a reproducing kernel Hilbert space realization. Above one a two-point imaginary obstruction transfers via Cauchy's formula to a strict real Gram witness. Interval indicators give a negative quadratic form and compact self-adjoint spectral theory gives the eigenvalue.

## References

- Truth anchor: `D5/S3/HilbertOperators/BakerQuarticThreshold.L2RealLine`
- Truth anchor: `D5/S3/HilbertOperators/BakerQuarticThreshold.RealizesIntegral`
- Truth anchor: `D5/S3/HilbertOperators/BakerQuarticThreshold.claim`
- Truth anchor: `D5/S3/HilbertOperators/BakerQuarticThreshold.result`
- Dependency: [D5/S3/HilbertOperators/BakerQuarticGramNegativity](BakerQuarticGramNegativity.md)
