# Bounds for the first feasible correction

## Abstract

The least feasible exponent lies strictly above half the parameter and at most at the parameter.

**Theorem 1.1 (Bounds for the first feasible correction).**

$$\forall n: \mathbb{N}, 2 \le n \Rightarrow (\operatorname{floor}(n / 2) + 1 \le \operatorname{leastExponent}(n) \land \operatorname{leastExponent}(n) \le n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/Threshold.leastExponent_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive n, leastExponent(n) is the least natural k for which base(n)ᵏ times quadratic has nonnegative coefficients. The central coefficients satisfy a derivative recurrence. Together with nonnegativity at the center, it forces n² + 1 ≤ 2nk.

**Theorem 1.2 (Feasibility in Laurent coordinates).**

$$\forall n: \mathbb{N}, \forall k: \mathbb{N}, \operatorname{LaurentNonneg}(\operatorname{symmetricBase}(n)^{k} \cdot signedFactor) \Leftrightarrow \operatorname{Nonneg}(\operatorname{base}(n)^{k} \cdot quadratic)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/Threshold.laurent_feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symmetric base is Y⁻¹ base(n) and the signed factor is Y⁻¹ quadratic, both in the Laurent variable Y. LaurentNonneg tests every integer exponent and Nonneg tests every natural degree in an ordinary polynomial.

## References

- Truth anchor: `D5/S3/Factorization/VegaCoso/Threshold.laurent_feasible_iff`
- Truth anchor: `D5/S3/Factorization/VegaCoso/Threshold.leastExponent_bounds`
- Dependency: [D5/S3/Factorization/VegaCoso/Positivity](Positivity.md)
