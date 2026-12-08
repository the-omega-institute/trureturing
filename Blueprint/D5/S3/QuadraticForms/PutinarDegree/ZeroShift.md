# The unshifted square product obstruction

## Abstract

The unshifted square product obstruction

**Definition 1.1 (Real polynomials on the square).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.SquarePoly`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.SquarePoly` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The carrier is the polynomial ring over ℝ in two variables.

**Definition 1.2 (Square generators).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.generator`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.generator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For each of the two indices i, the generator is 1 − Xᵢ².

**Theorem 1.3 (Generator evaluation).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.eval_generator`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.eval_generator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

At a real two-coordinate point a, generator i evaluates to 1 − aᵢ².

**Definition 1.4 (Shifted product).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.squareShift`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.squareShift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The polynomial is (1 − X₀²)(1 − X₁²) + δ for real δ.

**Definition 1.5 (Global polynomial nonnegativity).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.GloballyNonnegative`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.GloballyNonnegative` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

An arbitrary real bivariate polynomial is globally nonnegative when it has nonnegative evaluation at every real two-coordinate point.

**Definition 1.6 (Relaxed weighted degree certificate).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.HasDegreeBoundedDecomposition`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.HasDegreeBoundedDecomposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

There exist three globally nonnegative polynomials s₀, sₓ, sᵧ with shifted product equal to s₀ + sₓgₓ + sᵧgᵧ. The total degrees of all three full summands are at most the natural cap d.

**Theorem 1.7 (Analytic coordinate derivative of polynomial evaluation).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.has_deriv_at_eval_update`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.has_deriv_at_eval_update` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For a real multivariate polynomial on any index type with decidable equality, vary just coordinate i of a point. At every slice parameter the analytic derivative equals evaluation of the formal i-th partial at the updated point.

**Theorem 1.8 (Mixed derivative obstruction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.no_square_product_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.no_square_product_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every three globally nonnegative square polynomials, the unshifted product cannot equal their weighted sum s₀ + sₓgₓ + sᵧgᵧ. Along either open face the unweighted coefficient and the coefficient of the positive generator vanish. Global nonnegativity forces their normal derivatives to vanish there, and continuity extends the vanishing to the corner. Differentiating along one closed face gives zero mixed derivative for the unweighted term. The product rule gives zero mixed derivative for each weighted term, while the unshifted product has mixed derivative 4 at the corner.

**Theorem 1.9 (No certificate at zero shift).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.no_zero_shift`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.no_zero_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every natural d the relaxed certificate with shift zero fails by the mixed derivative obstruction.

## References

- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.GloballyNonnegative`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.HasDegreeBoundedDecomposition`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.SquarePoly`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.eval_generator`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.generator`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.has_deriv_at_eval_update`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.no_square_product_decomposition`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.no_zero_shift`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/ZeroShift.squareShift`
- Dependency: [D5/S3/Analytic/Polynomial/CoordinateDerivative](../../Analytic/Polynomial/CoordinateDerivative.md)
