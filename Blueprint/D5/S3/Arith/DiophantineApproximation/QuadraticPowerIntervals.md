# Nested rational intervals from powers of a quadratic number

## Abstract

Consecutive powers of a + b√D bound strictly nested rational intervals around √D exactly when a and D b² − a² are positive; the widths are exact and the geometric modulus is sharp.

Fix natural numbers D, a, b, c with a² + c = D b². Define natural sequences by p_0 = a, q_0 = b, p_{k+1} = a p_k + D b q_k and q_{k+1} = b p_k + a q_k, so that p_k + q_k √D = (a + b√D)^{k+1}, and write x_k = p_k / q_k. All statements are equalities and inequalities between natural numbers; an inequality between fractions is written after cross multiplication. The choice D = 2, a = b = c = 1 gives the Pell sequence 1/1, 3/2, 7/5, 17/12. The choice a = b = 1, c = D − 1 is available for every D ≥ 2.

The equation a² + c = D b² says that the norm of a + b√D is −c, hence at most 0; no assumption that D is not a square is used. Both sequences satisfy X_{k+2} = 2a X_{k+1} + c X_k, with nonnegative coefficients. Therefore x_{k+2} is a weighted average of x_{k+1} and x_k, which is the source of the nesting.

**Theorem 1.1 (The norm alternates in sign).**

$$\forall D \in Nat, a \in Nat, b \in Nat, c \in Nat,\; a^{2} + c = D \cdot b^{2} \Rightarrow \left(\forall n \in Nat,\; \left(p_{2 \cdot n}\right)^{2} + c^{2 \cdot n + 1} = D \cdot \left(q_{2 \cdot n}\right)^{2} \land D \cdot \left(q_{2 \cdot n + 1}\right)^{2} + c^{2 \cdot n + 2} = \left(p_{2 \cdot n + 1}\right)^{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.norm_alternates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In signed form this is p_k² − D q_k² = (−c)^{k+1}. The step computes p_{k+1}² = m + c D q_k² and D q_{k+1}² = m + c p_k² with the same mixed term m = a p_k p_{k+1} + a D q_k q_{k+1}, so each step multiplies the difference by c and exchanges its sides.

**Theorem 1.2 (Consecutive cross products).**

$$\forall D \in Nat, a \in Nat, b \in Nat, c \in Nat,\; a^{2} + c = D \cdot b^{2} \Rightarrow \left(\forall n \in Nat,\; p_{2 \cdot n} \cdot q_{2 \cdot n + 1} + b \cdot c^{2 \cdot n + 1} = p_{2 \cdot n + 1} \cdot q_{2 \cdot n} \land p_{2 \cdot n + 2} \cdot q_{2 \cdot n + 1} + b \cdot c^{2 \cdot n + 2} = p_{2 \cdot n + 1} \cdot q_{2 \cdot n + 2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.cross_determinant_alternates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In signed form this is p_{k+1} q_k − p_k q_{k+1} = b c (−c)^k. When the denominators are positive, the distance between x_k and x_{k+1} is exactly b c^{k+1} / (q_k q_{k+1}). The induction uses the common two-step recurrence: the term with coefficient 2a cancels, and the remaining term reverses the two factors.

**Theorem 1.3 (Strict nesting and the enclosed square root).**

$$\forall D \in Nat, a \in Nat, b \in Nat, c \in Nat,\; a^{2} + c = D \cdot b^{2} \Rightarrow \left(\left(\forall n \in Nat,\; \left(0 < q_{2 \cdot n} \land 0 < q_{2 \cdot n + 1}\right) \land \left(\left(p_{2 \cdot n} \cdot q_{2 \cdot n + 2} < p_{2 \cdot n + 2} \cdot q_{2 \cdot n} \land \left(p_{2 \cdot n + 2} \cdot q_{2 \cdot n + 3} < p_{2 \cdot n + 3} \cdot q_{2 \cdot n + 2} \land p_{2 \cdot n + 3} \cdot q_{2 \cdot n + 1} < p_{2 \cdot n + 1} \cdot q_{2 \cdot n + 3}\right)\right) \land \left(\left(p_{2 \cdot n}\right)^{2} < D \cdot \left(q_{2 \cdot n}\right)^{2} \land D \cdot \left(q_{2 \cdot n + 1}\right)^{2} < \left(p_{2 \cdot n + 1}\right)^{2}\right)\right)\right) \Leftrightarrow \left(0 < a \land 0 < c\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.strict_nesting_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At stage n the left side states x_{2n} < x_{2n+2} < x_{2n+3} < x_{2n+1} together with x_{2n}² < D < x_{2n+1}², and records that the denominators are positive. The intervals [x_{2n}, x_{2n+1}], [x_{2n+2}, x_{2n+1}] and [x_{2n+2}, x_{2n+3}] are therefore strictly nested, and each step moves exactly one endpoint. Sufficiency combines the cross products with the two-step recurrence. For necessity, the inequality x_0 < x_2 already forces 2 a b c to be nonzero. If a = 0, the denominators with odd index vanish; if c = 0, every x_k with a nonzero denominator has square D and the intervals are single points.

**Theorem 1.4 (A sharp modulus for the widths).**

$$\forall D \in Nat, a \in Nat, b \in Nat, c \in Nat,\; a^{2} + c = D \cdot b^{2} \Rightarrow \left(\forall k \in Nat,\; 2 \cdot a \cdot b^{2} \cdot (4 \cdot a^{2} + c)^{k} \le q_{k} \cdot q_{k + 1} \land \left(2 \cdot a \cdot b^{2} \cdot (4 \cdot a^{2} + c)^{k} = q_{k} \cdot q_{k + 1} \Leftrightarrow \left(k \le 1 \lor \left(a = 0 \lor c = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.sharp_denominator_modulus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factor in the formal statement is (a + a)(a + a) + c = 4a² + c. It arises from q_{k+1} ≥ 2a q_k, which gives q_{k+2} ≥ (4a² + c) q_k. For positive a and c the width of the interval at index k is thus at most c^{k+1} / (2ab (4a² + c)^k), with equality exactly for k = 0 and k = 1. For D = 2 and a = b = c = 1 the widths are 1/(q_k q_{k+1}) ≤ 1/(2·5^k).

## References

- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.cross_determinant_alternates`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.norm_alternates`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.sharp_denominator_modulus`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.strict_nesting_iff`
