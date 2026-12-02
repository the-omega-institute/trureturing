# Feasibility in Laurent coordinates

## Abstract

Coefficientwise nonnegativity is invariant under the shifts relating the two coordinates.

**Theorem 1.1 (Feasibility in Laurent coordinates).**

$$\forall n: \mathbb{N}, \forall k: \mathbb{N}, \operatorname{LaurentNonneg}(\operatorname{symmetricBase}(n)^{k} \cdot signedFactor) \Leftrightarrow \operatorname{Nonneg}(\operatorname{base}(n)^{k} \cdot quadratic)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/Laurent.laurent_feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symmetric base is Y⁻¹ base(n) and the signed factor is Y⁻¹ quadratic, both in the Laurent variable Y. LaurentNonneg tests every integer exponent and Nonneg tests every natural degree in an ordinary polynomial.

## References

- Truth anchor: `D5/S3/Factorization/VegaCoso/Laurent.laurent_feasible_iff`
- Dependency: [D5/S3/Factorization/VegaCoso/Threshold](Threshold.md)
