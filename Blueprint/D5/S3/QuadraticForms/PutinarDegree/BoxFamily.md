# The box family and top-face restriction

## Abstract

The box family and top-face restriction

**Definition 1.1 (Real box polynomials).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.BoxPoly`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.BoxPoly` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The carrier is the real polynomial ring on three variables x, y, z.

**Definition 1.2 (Fixed box generators).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.boxGenerators`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.boxGenerators` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The three generators in order are 1 − x², 1 − y² and z(1 − z).

**Definition 1.3 (Two-parameter box polynomial).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.boxFamily`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.boxFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For real ε and δ the polynomial is ε(1 − z)²(x² + y²) + z(1 − z) + z²((1 − x²)(1 − y²) + δ).

**Definition 1.4 (Truncated quadratic module).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.PutinarAtMost`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.PutinarAtMost` (`✓ std3`).

*Citation.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For any variable type and finite generator index type, a polynomial p belongs at natural cap d precisely when there are native sums of squares s₀ and sᵢ with p = s₀ + ∑ᵢ sᵢgᵢ, deg s₀ ≤ d and deg(sᵢgᵢ) ≤ d for each i. This is the full weighted degree convention of Section 2.1.

**Theorem 1.5 (Finite cap for an SOS representation).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.exists_putinar_at_most_of_sos`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.exists_putinar_at_most_of_sos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

A finite SOS representation belongs to a truncated quadratic module. A cap is the maximum of the unweighted degree and the sum of the degrees of the full weighted terms.

**Definition 1.6 (Top-face polynomial map).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.atOne`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.atOne` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The ring homomorphism substitutes x, y, 1 for x, y, z respectively.

**Theorem 1.7 (First generator after restriction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_x`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_x` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The first box generator maps to the first square generator.

**Theorem 1.8 (Second generator after restriction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_y`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_y` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The second box generator maps to the second square generator.

**Theorem 1.9 (Third generator after restriction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_z`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_z` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

The third box generator maps to zero.

**Theorem 1.10 (Shifted product on the top face).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_box_family`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_box_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every ε and δ restriction of the box polynomial gives the shifted square product at shift δ.

**Theorem 1.11 (First weighted product after restriction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_x`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_x` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every box polynomial s, restriction of s times the first box generator is the restriction of s times the first square generator.

**Theorem 1.12 (Second weighted product after restriction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_y`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_y` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every box polynomial s, restriction of s times the second box generator is the restriction of s times the second square generator.

**Theorem 1.13 (Third weighted product after restriction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_z`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_z` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every box polynomial s, restriction of s times the third box generator is zero.

**Theorem 1.14 (Restriction of the certificate identity).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.restrict_equation_at_one`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.restrict_equation_at_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For all ε, δ, s₀ and triples s satisfying the box polynomial identity, the shifted square product equals the restricted s₀ plus the restricted first and second weights times their square generators.

**Theorem 1.15 (Ring homomorphisms preserve sums of squares).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.is_sum_sq_map_ring_hom`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.is_sum_sq_map_ring_hom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

A ring homomorphism between semirings sends a sum of squares to a sum of squares.

**Theorem 1.16 (Global nonnegativity after restriction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_nonnegative`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every box polynomial that is a native sum of squares its restriction is globally nonnegative on all of ℝ².

**Theorem 1.17 (Degree under top-face restriction).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_total_degree_le`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_total_degree_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every box polynomial, total degree of its top-face restriction is at most its original total degree.

**Theorem 1.18 (Restriction preserves the full degree cap).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.restrict_certificate_at_one`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.restrict_certificate_at_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For all natural d and real ε, δ, membership of the box family in the degree-d truncated quadratic module implies a globally nonnegative decomposition of the square shift at the same cap d. The degree inequality applies separately to the unweighted and full weighted products.

## References

- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.BoxPoly`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.PutinarAtMost`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.atOne`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_box_family`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_x`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_y`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_generator_z`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_nonnegative`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_total_degree_le`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_x`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_y`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.at_one_weighted_z`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.boxFamily`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.boxGenerators`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.exists_putinar_at_most_of_sos`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.is_sum_sq_map_ring_hom`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.restrict_certificate_at_one`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFamily.restrict_equation_at_one`
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/ZeroShift](ZeroShift.md)
