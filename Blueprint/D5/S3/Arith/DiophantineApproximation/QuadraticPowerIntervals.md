# Nested rational intervals from powers of a quadratic number

## Abstract

For all natural D, a, b, consecutive powers of a + b√D bound strictly nested rational intervals around √D exactly when a > 0 and a² < D b², and any single stage decides this. The widths are exact and lie between two explicit geometric bounds.

Fix natural numbers D, a, b. Define natural sequences by p_0 = a, q_0 = b, p_{k+1} = a p_k + D b q_k and q_{k+1} = b p_k + a q_k, so that p_k + q_k √D = (a + b√D)^{k+1}, and write x_k = p_k / q_k. All statements are equalities and inequalities between natural numbers; an inequality between fractions is written after cross multiplication. The choice D = 2, a = b = c = 1 gives the Pell sequence 1/1, 3/2, 7/5, 17/12. The choice a = b = 1 works for every D ≥ 2.

When a² ≤ D b², write c = D b² − a², stated without subtraction as a² + c = D b²; then a + b√D has norm −c. This equation is the hypothesis of all theorems below except the nesting theorem. No assumption that D is not a square is used. Under the hypothesis both sequences satisfy X_{k+2} = 2a X_{k+1} + c X_k, with nonnegative coefficients. Therefore x_{k+2} is a weighted average of x_{k+1} and x_k, which is the source of the nesting.

**Theorem 1.1 (The norm alternates in sign).**

$$\forall D \in Nat, a \in Nat, b \in Nat, c \in Nat,\; a^{2} + c = D \cdot b^{2} \Rightarrow \left(\forall n \in Nat,\; \left(p_{2 \cdot n}\right)^{2} + c^{2 \cdot n + 1} = D \cdot \left(q_{2 \cdot n}\right)^{2} \land D \cdot \left(q_{2 \cdot n + 1}\right)^{2} + c^{2 \cdot n + 2} = \left(p_{2 \cdot n + 1}\right)^{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.norm_alternates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In signed form this is p_k² − D q_k² = (−c)^{k+1}; the two conjuncts are the cases k = 2n and k = 2n + 1. This is the multiplicativity of the norm on powers of a + b√D; it serves the nesting theorem below. The hypothesis cannot be dropped: the first conjunct at n = 0 is the hypothesis itself. The step computes p_{k+1}² = m + c D q_k² and D q_{k+1}² = m + c p_k² with the same mixed term m = a p_k p_{k+1} + a D q_k q_{k+1}, so each step multiplies the difference by c and exchanges its sides.

**Theorem 1.2 (Consecutive cross products).**

$$\forall D \in Nat, a \in Nat, b \in Nat, c \in Nat,\; a^{2} + c = D \cdot b^{2} \Rightarrow \left(\forall n \in Nat,\; p_{2 \cdot n} \cdot q_{2 \cdot n + 1} + b \cdot c^{2 \cdot n + 1} = p_{2 \cdot n + 1} \cdot q_{2 \cdot n} \land p_{2 \cdot n + 2} \cdot q_{2 \cdot n + 1} + b \cdot c^{2 \cdot n + 2} = p_{2 \cdot n + 1} \cdot q_{2 \cdot n + 2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.cross_determinant_alternates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In signed form this is p_{k+1} q_k − p_k q_{k+1} = b c (−c)^k; the two conjuncts are the cases k = 2n and k = 2n + 1. It serves the nesting theorem below. The hypothesis is needed: for D = 2, a = b = 1 the first conjunct at n = 0 reads 2 + c = 3, which forces c = 1. When the denominators are positive, the distance between x_k and x_{k+1} is exactly b c^{k+1} / (q_k q_{k+1}). The induction uses the common two-step recurrence: the term with coefficient 2a cancels, and the remaining term reverses the two factors.

**Theorem 1.3 (Any single stage decides the infinite nested chain).**

$$\forall D \in Nat, a \in Nat, b \in Nat,\; \forall n \in Nat,\; \left(p_{2 \cdot n} \cdot q_{2 \cdot n + 2} < p_{2 \cdot n + 2} \cdot q_{2 \cdot n} \Leftrightarrow \left(0 < a \land a^{2} < D \cdot b^{2}\right)\right) \land \left(\left(\left(0 < q_{2 \cdot n} \land 0 < q_{2 \cdot n + 1}\right) \land \left(\left(p_{2 \cdot n} \cdot q_{2 \cdot n + 2} < p_{2 \cdot n + 2} \cdot q_{2 \cdot n} \land \left(p_{2 \cdot n + 2} \cdot q_{2 \cdot n + 3} < p_{2 \cdot n + 3} \cdot q_{2 \cdot n + 2} \land p_{2 \cdot n + 3} \cdot q_{2 \cdot n + 1} < p_{2 \cdot n + 1} \cdot q_{2 \cdot n + 3}\right)\right) \land \left(\left(p_{2 \cdot n}\right)^{2} < D \cdot \left(q_{2 \cdot n}\right)^{2} \land D \cdot \left(q_{2 \cdot n + 1}\right)^{2} < \left(p_{2 \cdot n + 1}\right)^{2}\right)\right)\right) \Leftrightarrow \left(0 < a \land a^{2} < D \cdot b^{2}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.strict_nesting_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Stage n states x_{2n} < x_{2n+2} < x_{2n+3} < x_{2n+1} together with x_{2n}² < D < x_{2n+1}², and records that the denominators are positive. The intervals [x_{2n}, x_{2n+1}], [x_{2n+2}, x_{2n+1}] and [x_{2n+2}, x_{2n+3}] are therefore strictly nested, and each step moves exactly one endpoint. No relation between a² and D b² is assumed. Since the condition on the right does not mention n, one upward move x_{2n} < x_{2n+2} at any index, or one stage, forces every stage; if the condition fails, no stage holds. The positivity of q_{2n} is implied by the upward move and is listed for readability. Necessity rests on p_{k+2} q_k − p_k q_{k+2} = 2ab(D q_k² − p_k²): the two cross products share a term, and if D b² ≤ a² then D q_k² ≤ p_k² for every k by induction. Sufficiency takes c = D b² − a² > 0 and combines the cross products with the two-step recurrence and the positivity of every denominator. Both conditions are needed. For D = 2, a = 0, b = 1 the denominator q_1 is 0; for D = 1, a = 2, b = 1 the sequence begins 2, 5/4, 14/13 and decreases. The equality case a² = D b² gives a constant value whenever the denominator is nonzero. These examples are elementary hand calculations.

**Theorem 1.4 (Lower bound for the denominator product).**

$$\forall D \in Nat, a \in Nat, b \in Nat, c \in Nat,\; a^{2} + c = D \cdot b^{2} \Rightarrow \left(\forall k \in Nat,\; 2 \cdot a \cdot b^{2} \cdot (4 \cdot a^{2} + c)^{k} \le q_{k} \cdot q_{k + 1} \land \left(2 \cdot a \cdot b^{2} \cdot (4 \cdot a^{2} + c)^{k} = q_{k} \cdot q_{k + 1} \Leftrightarrow \left(k \le 1 \lor \left(a = 0 \lor c = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.sharp_denominator_modulus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The formal statement writes 4a² + c as (a + a)(a + a) + c. The bound arises from q_{k+1} ≥ 2a q_k, which gives q_{k+2} ≥ (4a² + c) q_k. For positive a and c the width of the interval at index k is thus at most c^{k+1} / (2ab (4a² + c)^k), with equality exactly for k = 0 and k = 1. For a > 0 the bound is sharp in the following sense: among geometric lower bounds with the initial constant 2ab² that hold from k = 0 on, none has a base larger than 4a² + c, because equality holds at k = 1. For a = 0 the constant 2ab² is zero and every base works. The hypothesis is needed: for D = 2, a = b = 1 the correct c is 1, and with c = 2 the bound at k = 1 would read 12 ≤ 10. The base is not the asymptotic growth factor. For D = 2 and a = b = c = 1 the widths satisfy 1/(q_k q_{k+1}) ≤ 1/(2·5^k), while the products are 2, 10, 60, 348, 2030 and their successive ratios tend to (1 + √2)² ≈ 5.828; the limit is a classical fact not formalized here.

**Theorem 1.5 (Upper bound for the denominator product).**

$$\forall D \in Nat, a \in Nat, b \in Nat, c \in Nat,\; a^{2} + c = D \cdot b^{2} \Rightarrow \left(\forall k \in Nat,\; q_{k + 1} \cdot q_{k + 2} \le 2 \cdot a \cdot b^{2} \cdot (4 \cdot a^{2} + c) \cdot (4 \cdot a^{2} + 2 \cdot c)^{k} \land \left(q_{k + 1} \cdot q_{k + 2} = 2 \cdot a \cdot b^{2} \cdot (4 \cdot a^{2} + c) \cdot (4 \cdot a^{2} + 2 \cdot c)^{k} \Leftrightarrow \left(k \le 1 \lor \left(a = 0 \lor c = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.denominator_product_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The formal statement writes 4a² + c as (a + a)(a + a) + c and 4a² + 2c as (a + a)(a + a) + (c + c). The first step from q_0 q_1 to q_1 q_2 has the exact factor 4a² + c. For every later step, one application of the recurrence inside itself gives q_{k+3} = (4a² + c) q_{k+1} + c (2a q_k), and 2a q_k ≤ q_{k+1} gives the factor 4a² + 2c. This factor is attained at k = 0, where q_3 = (4a² + 2c) q_1, so no smaller factor bounds q_{k+3} / q_{k+1} at every k when a, c > 0. With the lower bound, the width at index k + 1 lies between c^{k+2} / (2ab (4a² + c)(4a² + 2c)^k) and c^{k+2} / (2ab (4a² + c)^{k+1}) when a and c are positive. For D = 2 and a = b = c = 1 this reads 10·5^k ≤ q_{k+1} q_{k+2} ≤ 10·6^k. The hypothesis is needed: for D = 2, a = b = 1 and c = 0 the bound at k = 0 would read 10 ≤ 8.

## References

- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.cross_determinant_alternates`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.denominator_product_upper_bound`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.norm_alternates`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.sharp_denominator_modulus`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals.strict_nesting_iff`
