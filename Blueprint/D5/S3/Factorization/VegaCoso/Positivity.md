# Coefficient absorption at exponent n

## Abstract

Positive natural n makes the corrected ordinary polynomial coefficientwise nonnegative.

**Theorem 1.1 (Coefficient absorption at exponent n).**

$$\forall n: \mathbb{N}, 0 < n \Rightarrow \operatorname{Nonneg}(\operatorname{base}(n)^{n} \cdot quadratic)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/Positivity.nonneg_at_n` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here base(n) = (Y + n)(nY + 1), quadratic = Y² − Y + 1, and Nonneg asserts that every coefficient is nonnegative. The binomial coefficient comparison for (Y + n)ⁿ controls the interior terms, and the constant and linear terms follow separately.

## References

- Truth anchor: `D5/S3/Factorization/VegaCoso/Positivity.nonneg_at_n`
