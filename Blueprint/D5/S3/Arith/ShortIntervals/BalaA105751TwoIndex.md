# Two-index gcd bound for Bala's sequence

## Abstract

Short Gaussian products bound the common prime power of two nearby A105751 terms.

**Definition 1.1 (Gaussian interval product).**

$$\forall n \in \mathbb{N}, m \in \mathbb{N},\; \operatorname{P}(n, m) = \prod_{n < k \le m} (1 + ki)$$

*Formalization.* `D5/S3/Arith/ShortIntervals/BalaA105751TwoIndex.intervalProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write P(n,m) for the product of 1 + ki over n < k ≤ m. The imaginary part of P(0,m) is OEIS A105751(m). The index-zero factor in the published product equals one.

**Theorem 1.2 (Interval nonvanishing and the common prime power).**

$$\forall p \in \mathbb{N}, n \in \mathbb{N}, m \in \mathbb{N},\; \left(\left(\left(\operatorname{Prime}(p) \land 1 \le n\right) \land n < m\right) \land m \le 2 \cdot n\right) \Rightarrow \left(\left(\left(\operatorname{Im}(\operatorname{P}(n, m)) \neq 0 \land \left|\operatorname{Im}(\operatorname{P}(n, m))\right| \le (2 \cdot n + 1)^{m - n}\right) \land \operatorname{gcd}(\operatorname{Im}(\operatorname{P}(0, n)), \operatorname{Im}(\operatorname{P}(0, m))) = \operatorname{gcd}(\operatorname{Re}(\operatorname{P}(0, n)), \operatorname{Im}(\operatorname{P}(0, n))) \cdot \operatorname{gcd}((\operatorname{Im}(\operatorname{P}(0, n))/\operatorname{gcd}(\operatorname{Re}(\operatorname{P}(0, n)), \operatorname{Im}(\operatorname{P}(0, n)))), \operatorname{Im}(\operatorname{P}(n, m)))\right) \land p^{\operatorname{padicValNat}(p, \operatorname{gcd}(\operatorname{Im}(\operatorname{P}(0, n)), \operatorname{Im}(\operatorname{P}(0, m))))} \le p^{\operatorname{padicValNat}(p, \operatorname{gcd}(\operatorname{Re}(\operatorname{P}(0, n)), \operatorname{Im}(\operatorname{P}(0, n))))} \cdot (2 \cdot n + 1)^{m - n}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ShortIntervals/BalaA105751TwoIndex.twoIndexBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write X and Y for the real and imaginary parts of P(0,n), W for the imaginary part of P(0,m), V for the imaginary part of P(n,m), and g for gcd(X,Y). The gcd takes values in the natural numbers. The quotient Y/g is computed in the integers.

Rotating each interval factor by a quarter turn gives k − i. The magnitude of the total angle is the sum of arctan(1/k), which is positive and bounded by (m − n)/(n + 1) < 1. Both coordinates are therefore nonzero, and quarter turns preserve their nonvanishing. The product of the individual norm bounds gives the bound on the absolute value of V.

Split P(0,m) at n to express W as X times V plus a multiple of Y. After taking out the common content g, coprimality removes the remaining real coordinate from the gcd. The remaining prime power divides the nonzero absolute value of V. Bala's pointwise split-prime asymptotic remains open.

## References

- Truth anchor: `D5/S3/Arith/ShortIntervals/BalaA105751TwoIndex.intervalProduct`
- Truth anchor: `D5/S3/Arith/ShortIntervals/BalaA105751TwoIndex.twoIndexBound`
