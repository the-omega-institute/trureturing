# Boundary Hessian margin of the box family

## Abstract

Boundary Hessian margin of the box family

**Definition 1.1 (Box point type).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxPoint`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxPoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

A point is a real three-coordinate vector.

**Definition 1.2 (Feasible points).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxFeasible`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxFeasible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

Every one of the three box generators evaluates nonnegatively.

**Definition 1.3 (Feasible zeros).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxZeroSet`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxZeroSet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For a box polynomial p take exactly the feasible points where p evaluates to zero.

**Theorem 1.4 (The fixed feasible box).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every point a, feasibility is equivalent to a₀, a₁ in [−1,1] and a₂ in [0,1].

**Theorem 1.5 (Ball polynomial identity).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_archimedean_identity`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_archimedean_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The polynomial 3 − x² − y² − z² equals (1 − z)² + g₀ + g₁ + 2g₂.

**Theorem 1.6 (Ball polynomial certificate).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_archimedean_witness`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_archimedean_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

There exist an unweighted SOS and a triple of SOS weights with their full weighted sum equal to the ball polynomial 3 − x² − y² − z². The weights are 1, 1, 2 and the unweighted square is (1 − z)².

**Theorem 1.7 (Evaluation of the box polynomial).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.eval_box_family`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.eval_box_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For all real ε, δ and every point a, evaluation equals ε(1 − a₂)²(a₀² + a₁²) + a₂(1 − a₂) + a₂²((1 − a₀²)(1 − a₁²) + δ).

**Theorem 1.8 (Pointwise nonnegativity).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_nonnegative`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For ε ≥ 0 and δ ≥ 0 the family polynomial is nonnegative at every feasible point.

**Theorem 1.9 (Unique feasible zero).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_zero_set_eq_singleton`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_zero_set_eq_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For ε > 0 and δ > 0 the feasible zero set is the singleton origin. Positivity of the shifted factor forces z = 0 and the remaining positive multiple of x² + y² forces x = y = 0.

**Definition 1.10 (Collected coefficient norm).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.coeffL1`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.coeffL1` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The coefficient norm is the sum of absolute values of every coefficient in the polynomial support.

**Theorem 1.11 (Exact norm of the collected polynomial).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_coeff_l1`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_coeff_l1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For ε ≥ 0 and δ ≥ 0 the coefficient norm is 6ε + 2|ε − 1| + 2 + δ, from nine distinct monomial exponents with their collected coefficients, allowing zero coefficients.

**Definition 1.12 (Polynomial gradient).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxGradient`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxGradient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The i-th component is the derivative at aᵢ of polynomial evaluation along coordinate i. The coordinate slice identity computes it by evaluating the formal i-th partial derivative.

**Definition 1.13 (Polynomial Hessian).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxHessian`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxHessian` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The entry at i,j is the derivative at aᵢ of gradient component j along coordinate i. Applying the coordinate slice identity to the j-th formal partial computes the entry by evaluating the iterated partial derivative.

**Definition 1.14 (Lagrangian for selected active constraints).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxLagrangian`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxLagrangian` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For polynomial p, selected finite subset J and multiplier vector λ, subtract ∑ over j in J of λⱼgⱼ from p.

**Definition 1.15 (Unit normal to the bottom face).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxZUnit`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxZUnit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The vector has coordinates (0,0,1).

**Theorem 1.16 (Active index at the origin).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_active_origin`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_active_origin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every generator index j, its evaluation at the origin is zero exactly when j is the third index.

**Theorem 1.17 (Gradient of the active generator).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_gradient_generator_z`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_gradient_generator_z` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

At the origin the gradient of the third generator equals (0,0,1).

**Theorem 1.18 (Gradient of the family).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_gradient_family`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_gradient_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every real ε and δ the gradient of the box polynomial at the origin is (0,0,1).

**Theorem 1.19 (Singleton Lagrangian).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_lagrangian_singleton`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_lagrangian_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every box polynomial p and the singleton third active index with multiplier one, the Lagrangian equals p minus the third generator.

**Theorem 1.20 (Exact Lagrangian Hessian).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_hessian_lagrangian`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_hessian_lagrangian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every ε, δ and all i,j, the origin Hessian for the singleton third index and unit multiplier is diagonal with first two entries 2ε and third entry 2(δ+1).

**Definition 1.21 (Squared Euclidean norm).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSquaredNorm`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSquaredNorm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For any point vector v the value is the sum of its three squared coordinates.

**Definition 1.22 (Multipliers supported on a subset).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxSupported`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxSupported` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

A vector has every coordinate outside the selected subset equal to zero.

**Definition 1.23 (Active-gradient linear map).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxNormal`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxNormal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For point a, subset J and vector w, sum wⱼ times the gradient of gⱼ at a over j in J.

**Definition 1.24 (Admissible subset and positive multiplier).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxAdmissible`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxAdmissible` (`✓ std3`).

*Citation.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For p, a, J and λ, each selected generator vanishes at a, the active-gradient map has trivial kernel on vectors supported on J, λ is supported on J with every selected entry positive, and the map sends λ to the gradient of p at a. This is full column rank and positive stationarity in Definition 1.

**Theorem 1.25 (Unique admissible subset and multiplier).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_admissible_origin`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_admissible_origin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every ε, δ, J and multiplier, admissibility for the family at the origin holds exactly for the singleton third index and multiplier (0,0,1). The empty subset cannot generate the nonzero family gradient.

**Definition 1.26 (Orthogonal tangent space).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxTangent`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxTangent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

A vector is tangent at a relative to J when its Euclidean inner product with each selected generator gradient vanishes.

**Definition 1.27 (Hessian quadratic form).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxHessianForm`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxHessianForm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For p, a and v, sum vᵢ Hᵢⱼ vⱼ over all pairs of indices.

**Theorem 1.28 (Tangent plane at the zero).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_tangent_origin`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_tangent_origin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For each vector v, tangency at the origin relative to the singleton third index is equivalent to v₂ = 0.

**Theorem 1.29 (Exact tangent curvature).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_tangent_curvature`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_tangent_curvature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For all ε, δ and vectors tangent at the origin relative to the singleton third index, the Lagrangian Hessian form with the unit multiplier equals 2ε times the squared Euclidean norm of the vector.

**Definition 1.30 (Boundary Hessian conditions).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxBoundaryHessian`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxBoundaryHessian` (`✓ std3`).

*Citation.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The polynomial is nonnegative on the feasible set and at every feasible zero there exists an admissible subset and multiplier such that the Lagrangian Hessian form is strictly positive on each nonzero tangent vector.

**Theorem 1.31 (Boundary Hessian condition for every positive pair).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_boundary_hessian`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_boundary_hessian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

When ε and δ are strictly positive the family satisfies BoxBoundaryHessian. The unique admissible subset and positive unit multiplier at the unique zero give positive definiteness on the tangent plane.

**Definition 1.32 (Unit active-gradient norm values).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxLICQValues`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxLICQValues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For given point and subset J, the set consists of square roots of squared norms of active-gradient images of supported vectors with squared Euclidean norm one.

**Definition 1.33 (Unit tangent Rayleigh values).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSOSCValues`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSOSCValues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For given polynomial, point, subset and multiplier, the set consists of Lagrangian Hessian form values on tangent vectors of squared Euclidean norm one.

**Definition 1.34 (Inactive constraint values).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSlackValues`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSlackValues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For a point the set consists of generator values different from zero, which are the positive slacks at feasible points.

**Definition 1.35 (Normalized boundary Hessian margin of the family).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxBeta`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxBeta` (`✓ std3`).

*Citation.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

Take the minimum of one and the infimum over the family's feasible zeros of the supremum over admissible subset and multiplier pairs. The inner minimum uses the smallest singular value of the active-gradient matrix, the minimum selected multiplier divided by the collected coefficient norm, the smallest tangent Hessian Rayleigh value divided by that norm, and the least inactive slack. At positive ε and δ all these extrema are on nonempty singleton value sets, so the empty-set conventions in Section 2.1 are immaterial.

**Definition 1.36 (Boundary Hessian condition number).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxKappa`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxKappa` (`✓ std3`).

*Citation.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For real ε and δ the family condition number is the reciprocal of boxBeta. On the positive pair domain it is the finite reciprocal of the paper's normalized margin.

**Theorem 1.37 (Exact normalized margin).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_beta_eq`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_beta_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For strictly positive ε and δ, the margin equals min(1,2ε) divided by 6ε + 2|ε − 1| + 2 + δ. The four local quantities are respectively 1, 1/‖f‖₁, 2ε/‖f‖₁ and 1.

**Theorem 1.38 (Exact conditioning).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_eq`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For strictly positive ε and δ, conditioning equals (6ε + 2|ε − 1| + 2 + δ)/min(1,2ε).

**Theorem 1.39 (Condition number for small ε).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_eq_of_small`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_eq_of_small` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For 0 < ε ≤ 1/2 and δ > 0 the condition number equals (4 + 4ε + δ)/(2ε).

**Theorem 1.40 (Uniform inverse-parameter conditioning).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For 0 < ε ≤ 1/2 and 0 < δ ≤ 1, the condition number lies between 2/ε and 4/ε.

## References

- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxAdmissible`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxBoundaryHessian`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxFeasible`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxPoint`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxSupported`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.BoxTangent`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxBeta`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxGradient`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxHessian`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxHessianForm`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxKappa`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxLICQValues`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxLagrangian`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxNormal`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSOSCValues`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSlackValues`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxSquaredNorm`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxZUnit`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.boxZeroSet`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_active_origin`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_admissible_origin`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_archimedean_identity`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_archimedean_witness`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_beta_eq`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_boundary_hessian`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_coeff_l1`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_family_nonnegative`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_feasible_iff`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_gradient_family`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_gradient_generator_z`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_hessian_lagrangian`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_bounds`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_eq`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_kappa_eq_of_small`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_lagrangian_singleton`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_tangent_curvature`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_tangent_origin`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.box_zero_set_eq_singleton`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.coeffL1`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin.eval_box_family`
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/BoxFamily](BoxFamily.md)
