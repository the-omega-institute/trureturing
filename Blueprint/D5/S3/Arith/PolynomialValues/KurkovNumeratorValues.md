# Kurkov Numerator Evaluations and Factorial Blocks

## Abstract

Exact evaluations and factorial blocks for Kurkov's numerator polynomials.

Write F for A000522, P for the integer numerator indexed by n, and Q for the unit-step polynomial indexed by m. The n-th row of A248669 and A248670 uses Q at index n−1.

**Theorem 1.1 (Unit-step values and derivative).**

$$Q_{m}(0) = F_{m}, Q_{m + 1}(-1) = F_{m}, \operatorname{derivativeAt}\left(Q_{m}, 0\right) = (m)! \cdot \sum_{k < m} \frac{1}{k + 1} \cdot \sum_{j \le k} \frac{1}{(j)!}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.unit_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m≥0 the evaluations are Q_m(0)=F_m and Q_(m+1)(−1)=F_m. The derivative is evaluated at zero. The inner factorial sum includes 0! and extends through j=k, which corresponds to j<i when i=k+1. This is the index convention for OEIS A248670 and A093344.

**Theorem 1.2 (Ascending and descending coefficient rows).**

$$\operatorname{deg}\left(Q_{m}\right) = m, \operatorname{A248669}\left(m + 1\right) = \operatorname{coefficientsAscending}\left(Q_{m}\right), \operatorname{A248670}\left(m + 1\right) = \operatorname{coefficientsDescending}\left(Q_{m}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.coefficient_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Q_m has degree m. Its coefficients at indices 0 through m give row m+1 of A248669. Their reversal gives row m+1 of A248670. The coefficient recurrence follows by multiplying the preceding polynomial by X+m+1 and adding one.

**Theorem 1.3 (Constant coefficient and primitivity).**

$$\operatorname{coeff}\left(P_{n}, 0\right) = F_{n - 1}, \operatorname{IsPrimitive}\left(P_{n}\right) \Leftrightarrow \gcd(n,F_{n - 1}) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.source_constant_and_primitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n≥1 the constant term is F_(n−1). The leading coefficient is n^(n−1), and reduction modulo any prime dividing n gives only the constant coefficient. This gives the gcd criterion in the comments to OEIS A248667.

**Theorem 1.4 (Evaluation at one).**

$$P_{n}(1) = \left(\sum_{k < n} (k)! \cdot \operatorname{choose}\left(2 \cdot n - 1, k\right) = F_{2 \cdot n - 1} - \frac{(2 \cdot n - 1)!}{(n - 1)!} \cdot F_{n - 1}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.source_eval_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identities hold for n≥1. The binomial sum is Peter Bala's formula for A248668. Splitting the descending-factorial expansion at k=n gives the subtraction formula with F_(n−1) in the tail.

**Theorem 1.5 (A complete factorial block).**

$$\sum_{h \cdot m \le n < h \cdot m + h} \frac{(m)!^{h}}{(n)!} = \frac{(m)!^{h} \cdot P_{h}(m)}{(h \cdot m + h - 1)!}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.factorial_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For h > 0 the inclusive denominator indices run from hm through hm+h−1. The subtraction in that endpoint is natural subtraction, and at h = 0 the sum is empty. Rewriting each descending factorial relative to the last factorial in a nonempty block gives the grouping used in the comments to OEIS A248664 and A248665.

**Theorem 1.6 (Equality of the convergent series).**

$$\sum_{0 \le n} \frac{(\operatorname{floorQuotient}\left(n, h\right))!^{h}}{(n)!} = \sum_{0 \le m} \frac{(m)!^{h} \cdot P_{h}(m)}{(h \cdot m + h - 1)!}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.factorial_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For h≥2, quotient and remainder modulo h partition the original sum. The ratio of successive bounds on the first term of each block is at most one half. All terms are nonnegative, and the block series and the original series each converge.

**Theorem 1.7 (The unit block size).**

$$\neg \operatorname{Summable}\left(\operatorname{factorialTerm}\left(1\right)\right) \land \neg \operatorname{Summable}\left(\operatorname{blockTerm}\left(1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.factorial_series_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At h=1 all terms of both series are one and each series diverges.

## References

- Truth anchor: `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.coefficient_rows`
- Truth anchor: `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.factorial_block`
- Truth anchor: `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.factorial_series`
- Truth anchor: `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.factorial_series_one`
- Truth anchor: `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.source_constant_and_primitive`
- Truth anchor: `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.source_eval_one`
- Truth anchor: `D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.unit_values`
- Dependency: [D5/S1/Recurrence/Invariants/SelfReferentialQuotientFirstOccurrence](../../../S1/Recurrence/Invariants/SelfReferentialQuotientFirstOccurrence.md)
- Dependency: [D5/S3/Arith/PolynomialValues/KurkovA248667CompositeFactorization](KurkovA248667CompositeFactorization.md)
