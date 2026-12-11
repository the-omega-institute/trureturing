# Guarded equality in the leading-five spectral bound

## Abstract

Equality in the leading-five spectral bound for real five-by-five product-bounded Grams.

**Theorem 1.1 (Under the top-eigenvalue guard, the leading five sum to 19 exactly at (5, 4, 4, 4, 2)).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveGuardedEquality.raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveGuardedEquality.raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B be a real positive semidefinite Gram indexed by pairs in Fin 5 × Fin 5. For all real five-component vectors x and y, the quadratic form of B on their product vector is at most the product of their squared Euclidean norms. Order the raw eigenvalues of B in nonincreasing order with multiplicities and zeros, beginning at λ₀. Assume λ₀ ≥ 4. Then λ₀ + λ₁ + λ₂ + λ₃ + λ₄ = 19 if and only if (λ₀, λ₁, λ₂, λ₃, λ₄) = (5, 4, 4, 4, 2).

The prefix completion bounds give λ₀ ≤ 5, λ₁ ≤ 4, and λ₀ + λ₄ ≤ 7 under the guard. Equality of the sum forces λ₁ = λ₂ = λ₃ = 4 and λ₀ + λ₄ = 7. Fourth-eigenvalue rigidity then gives λ₄ ≤ 2. Together with λ₀ ≤ 5 this determines both endpoints. The displayed spectrum gives the reverse implication by summation.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveGuardedEquality.raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFourthEigenvalueRigidity](RealFiveByFiveFourthEigenvalueRigidity.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFivePrefixBound](RealFiveByFivePrefixBound.md)
