# Fixed-degree compactness obstruction

## Abstract

Fixed-degree compactness obstruction

**Theorem 1.1 (Closure at zero shift).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.degree_bounded_decomposition_zero_of_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.degree_bounded_decomposition_zero_of_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every natural cap d and real sequence δₙ converging to zero with δₙ ≤ 1 for all n, if every shifted square product has a globally nonnegative decomposition at cap d, then the zero shift also has one at that cap. The three coefficient polynomials s₀, sₓ, sᵧ are bounded by 3 on the interior grid because both generators are at least 3/4 there. Joint compactness, degree-preserving interpolation and passage to pointwise limits preserve global nonnegativity, the weighted degree caps and the polynomial identity, including caps below two.

**Definition 1.2 (Local exclusion at every degree cap).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.FixedDegreeObstruction`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.FixedDegreeObstruction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every natural d there exists a real η > 0 such that for every real δ with 0 < δ < η the relaxed weighted degree certificate at cap d is impossible.

**Theorem 1.3 (Fixed-degree exclusion for positive shifts).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.fixed_degree_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.fixed_degree_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every natural cap d there exists η > 0 such that all real 0 < δ < η admit no globally nonnegative decomposition of the shifted square product with the three full summands of degree at most d. Otherwise shifts can be chosen below 1/(n+1), producing a zero-shift certificate by the closure theorem and contradicting the corner mixed derivative.

## References

- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.FixedDegreeObstruction`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.degree_bounded_decomposition_zero_of_tendsto`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.fixed_degree_obstruction`
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/ZeroShift](ZeroShift.md)
