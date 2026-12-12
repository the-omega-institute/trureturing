# Exponential-field data and truncated sums

## Abstract

Exponential-field data and the two truncated sums.

**Definition 1.1 (Exponential field data).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] [\operatorname{LinearOrder}\left(F\right)] \forall e \in \operatorname{FieldExponential}\left(F\right),\; (\forall z \in F,\; 0 < e.\operatorname{exp}\left(z\right)) \land \left((\forall z \in F,\; \forall w \in F,\; e.\operatorname{exp}\left(z + w\right) = e.\operatorname{exp}\left(z\right) \cdot e.\operatorname{exp}\left(w\right)) \land \left((\forall z \in F,\; \forall w \in F,\; z < w \Rightarrow e.\operatorname{exp}\left(z\right) < e.\operatorname{exp}\left(w\right)) \land (\forall b \in F,\; 0 < b \Rightarrow \left(\exists z \in F,\; e.\operatorname{exp}\left(z\right) = b\right))\right)\right)$$

*Formalization.* `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.FieldExponential` (`✓ std3`).

*Citation.* Konstantin Kovalyov (2026). *On a fragment of the universal theory of the real exponential field and x^y-integer parts of its models*. DOI: [10.48550/arXiv.2612.01938](https://doi.org/10.48550/arXiv.2612.01938). URL: <https://arxiv.org/html/2612.01938v1#S5.Thmtheorem4>.

*Commentary.*

For a field F with a linear order, the structure holds a function from F to F and the four axioms EF0 through EF3 of Definition 2.16. The ordered-ring compatibility of the order is supplied separately in the theorem.

**Definition 1.2 (Logarithm on positive elements).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] [\operatorname{LinearOrder}\left(F\right)] \forall e \in \operatorname{FieldExponential}\left(F\right),\; \forall b \in F,\; 0 < b \Rightarrow e.\operatorname{exp}\left(e.\operatorname{log}\left(b\right)\right) = b$$

*Formalization.* `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.log` (`✓ std3`).

*Citation.* Konstantin Kovalyov (2026). *On a fragment of the universal theory of the real exponential field and x^y-integer parts of its models*. DOI: [10.48550/arXiv.2612.01938](https://doi.org/10.48550/arXiv.2612.01938). URL: <https://arxiv.org/html/2612.01938v1#S5.Thmtheorem4>.

*Commentary.*

The logarithm chooses a preimage using surjectivity onto the positive elements. Strict increase gives uniqueness. In the formulas the proof argument for positivity is suppressed. This is the inverse used in Definitions 2.16 and 2.18.

**Definition 1.3 (Field binomial coefficient).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] \forall k \in \mathbb{N},\; \forall y \in F,\; \operatorname{falling}\left(y, k\right) = \frac{\prod_{i\in \operatorname{range}\left(k\right)} (y - (i: F))}{(k!: F)}$$

*Formalization.* `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.falling` (`✓ std3`).

*Citation.* Konstantin Kovalyov (2026). *On a fragment of the universal theory of the real exponential field and x^y-integer parts of its models*. DOI: [10.48550/arXiv.2612.01938](https://doi.org/10.48550/arXiv.2612.01938). URL: <https://arxiv.org/html/2612.01938v1#S5.Thmtheorem4>.

*Commentary.*

The k-th falling Pochhammer polynomial evaluated at y is the product of y minus the field images of the indices from zero through k minus one. The empty product is one and the factorial is cast to F. Lean field division uses a/0 = 0. The factorials are nonzero in the ordered-field application.

**Definition 1.4 (Truncated exponential sum).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] \forall n \in \mathbb{N},\; \forall u \in F,\; \operatorname{truncExp}\left(n, u\right) = \sum_{k\in \operatorname{range}\left(n + 1\right)} \frac{u^{k}}{(k!: F)}$$

*Formalization.* `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.truncExp` (`✓ std3`).

*Citation.* Konstantin Kovalyov (2026). *On a fragment of the universal theory of the real exponential field and x^y-integer parts of its models*. DOI: [10.48550/arXiv.2612.01938](https://doi.org/10.48550/arXiv.2612.01938). URL: <https://arxiv.org/html/2612.01938v1#S5.Thmtheorem4>.

*Commentary.*

Both endpoints of the sum are included. The formula uses Lean field division, with a/0 = 0. In the ordered-field application the factorials are nonzero and this is E_n from Definition 2.17.

**Definition 1.5 (Truncated binomial sum).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] \forall n \in \mathbb{N},\; \forall y \in F,\; \forall x \in F,\; \operatorname{truncBinom}\left(n, y, x\right) = \sum_{k\in \operatorname{range}\left(n + 1\right)} \operatorname{falling}\left(y, k\right) \cdot x^{k}$$

*Formalization.* `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.truncBinom` (`✓ std3`).

*Citation.* Konstantin Kovalyov (2026). *On a fragment of the universal theory of the real exponential field and x^y-integer parts of its models*. DOI: [10.48550/arXiv.2612.01938](https://doi.org/10.48550/arXiv.2612.01938). URL: <https://arxiv.org/html/2612.01938v1#S5.Thmtheorem4>.

*Commentary.*

Both endpoints of the sum are included. Its coefficients use the same Lean field division as falling. In the ordered-field application this is the binomial sum in Question 5.4.

## References

- Truth anchor: `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.FieldExponential`
- Truth anchor: `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.falling`
- Truth anchor: `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.log`
- Truth anchor: `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.truncBinom`
- Truth anchor: `D5/S3/Analysis/KovalyovOddBernoulli/Estimates.truncExp`
