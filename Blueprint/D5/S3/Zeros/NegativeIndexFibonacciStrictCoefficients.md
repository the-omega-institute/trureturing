# Coefficient bounds for the strict reciprocal disk

## Abstract

A shrinking factorial majorant bounds the active reciprocal coefficients, with total at most 77/95 over any finite set of positive indices.

These real coefficient estimates support the strict amplitude bound in Mane v5, §8.5, Conjecture 8.8. The parameter q is the quotient h in the reciprocal root equation, so 1−n = qk+r. The repository’s Library note records the paper’s earlier version. `D5/L/Zeros/mane2026vanishing`. https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8

**Definition 1.1 (Rescaled binomial weight).**

$$\forall k \in \mathbb{N}, q \in \mathbb{N}, r \in \mathbb{N}, i \in \mathbb{N},\; (\operatorname{A}\left(k, q, r, i\right) : \mathbb{R}) = \frac{\frac{(\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{choose}\left(q - i, r + k \cdot i\right)\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{choose}\left(q, r\right)\right) : \mathbb{R})} \cdot \frac{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(q\right) : \mathbb{R})}^{k \cdot i}}{\left(1 - \frac{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(q\right) : \mathbb{R})}\right)^{k \cdot i + i}}$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.A` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The binomial coefficients are computed in ℕ and cast to ℝ before division. The radius R = r/q is real, while q−i is natural truncated subtraction and the exponents ki and ki+i are natural.

**Definition 1.2 (Rescaled linear factor at active indices).**

$$\forall k \in \mathbb{N}, q \in \mathbb{N}, r \in \mathbb{N}, i \in \mathbb{N},\; (\operatorname{b}\left(k, q, r, i\right) : \mathbb{R}) = \frac{(\operatorname{Nat}.\operatorname{cast}\left(r + k \cdot i\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(q - i\right) : \mathbb{R}) \cdot \frac{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(q\right) : \mathbb{R})}}$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.b` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For 0 < r and active indices 1 ≤ i with r+(k+1)i ≤ q, the rescaled linear factor is u−b(k,q,r,i) and has root b(k,q,r,i). The formula divides the natural index r+ki, cast to ℝ, by the product of the cast of q−i and the real radius.

**Definition 1.3 (Weight of the constant correction).**

$$\forall k \in \mathbb{N}, q \in \mathbb{N}, r \in \mathbb{N}, i \in \mathbb{N},\; (\operatorname{B}\left(k, q, r, i\right) : \mathbb{R}) = \operatorname{A}\left(k, q, r, i\right) \cdot \left(\operatorname{b}\left(k, q, r, i\right) - 1\right)$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.B` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Writing the weighted linear factor as A(u−1)−B centers it at u = 1.

**Definition 1.4 (Divided-difference norm bound).**

$$\forall k \in \mathbb{N}, q \in \mathbb{N}, r \in \mathbb{N}, i \in \mathbb{N},\; (\operatorname{m}\left(k, q, r, i\right) : \mathbb{R}) = (\operatorname{Nat}.\operatorname{cast}\left(k \cdot i\right) : \mathbb{R}) + (\operatorname{Nat}.\operatorname{cast}\left(k \cdot i + i\right) : \mathbb{R}) \cdot \frac{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(q - r\right) : \mathbb{R})}$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.m` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

When 0 < r < q, on the closed unit disk in the rescaled variable, m bounds the norm of the divided difference of the normalized factor at 1. Its radius quotient casts the natural difference q−r before division. When 0 < r < q it equals R/(1−R).

**Definition 1.5 (Factorial majorant).**

$$\forall k \in \mathbb{N}, r \in \mathbb{N}, i \in \mathbb{N},\; (\operatorname{L}\left(k, r, i\right) : \mathbb{R}) = \frac{(\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{factorial}\left(r\right)\right) : \mathbb{R}) \cdot (\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{R})^{k \cdot i}}{(\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{factorial}\left(r + k \cdot i\right)\right) : \mathbb{R})} \cdot \left(1 + \frac{(\operatorname{Nat}.\operatorname{cast}\left(k \cdot i\right) : \mathbb{R})^{2}}{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{R})}\right)$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.L` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With p = ki, the factorial weight α is r!·r^p/(r+p)! and the multiplier is 1+p²/r. The factorials are natural, and both quotients are real. The weight is nonnegative and independent of q.

**Theorem 1.6 (Pointwise bound for active coefficients).**

$$\forall k \in \mathbb{N}, q \in \mathbb{N}, r \in \mathbb{N}, i \in \mathbb{N},\; \left(\left(3 \le k \land \left(1 \le r \land r < k\right)\right) \land \left(1 \le i \land r + \left(k + 1\right) \cdot i \le q\right)\right) \Rightarrow \operatorname{A}\left(k, q, r, i\right) + \operatorname{B}\left(k, q, r, i\right) \cdot \operatorname{m}\left(k, q, r, i\right) \le \operatorname{L}\left(k, r, i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.A_add_B_mul_m_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* S. R. Mane (2026). *Identically vanishing k-generalized Fibonacci polynomials*. URL: <https://arxiv.org/abs/2507.11596v4>.

*Commentary.*

Under the displayed guards, set p = ki, s = q−r and D = A/α. The binomial ratio expresses D as the product of 1−t/s for 0 ≤ t < p+i divided by the product of 1−t/q for 0 ≤ t < i. Pairing the factors through t = i bounds D/(1−i/q) by (1−k/s)(1−(k−1)/s). In particular D ≤ 1, so A ≤ α.

The identity (b−1)m = (p²/r)·C uses the real factor C = (q+r/k)²/((q−i)(q−r)). Multiplying C by 1−i/q gives (1+r/s)(1+r/(kq))². The two retained factors bound this amplification because (1−k/s)(1+r/s) ≤ 1 and (1−(k−1)/s)(1+r/(kq))² ≤ 1. Thus DC ≤ 1 and Bm ≤ α·p²/r. Adding the two bounds gives L.

**Theorem 1.7 (Geometric bound for the total majorant).**

$$\forall k \in \mathbb{N}, r \in \mathbb{N}, s \in \operatorname{Finset}\left(\mathbb{N}\right),\; \left(\left(3 \le k \land \left(1 \le r \land r < k\right)\right) \land (\forall i \in \mathbb{N},\; i \in s \Rightarrow 1 \le i)\right) \Rightarrow \sum_{i \in s}\,\operatorname{L}\left(k, r, i\right) \le \frac{(77 : \mathbb{R})}{95}$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.sum_L_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* S. R. Mane (2026). *Identically vanishing k-generalized Fibonacci polynomials*. URL: <https://arxiv.org/abs/2507.11596v4>.

*Commentary.*

Increasing i by one appends k factors r/(r+ki+j+1) to the factorial weight, for 0 ≤ j < k. For i ≥ 1 the multiplier 1+(ki)²/r grows by a factor at most four. The first term is bounded at r = k−1, where it equals 11/15 at k = 3 and is at most 171/280 for k ≥ 4.

For k = 3 each term after the first is at most 2/21 times its predecessor. Bounding the appended factors at r = k−1 and i = 1 gives this rate and gives 9/220 at k = 4. For k ≥ 5 every appended factor is at most one half, so the step bound is 4·(1/2)^k ≤ 1/8. Thus 1/8 works uniformly for k ≥ 4.

Nonnegativity bounds the sum over any finite set of positive indices by the corresponding geometric total. These totals are (11/15)/(1−2/21) = 77/95 and (171/280)/(1−1/8) = 171/245 ≤ 77/95. The same bound applies to the sum of A+Bm over the positive active indices and is strictly below one.

## References

- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.A`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.A_add_B_mul_m_le`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.B`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.L`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.b`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.m`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients.sum_L_le`
