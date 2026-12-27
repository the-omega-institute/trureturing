# The Pell intervals around the square root of two

## Abstract

Widths of the Pell intervals around √2, a level by which each rational has left, the square.

Write (1 + √2)^(k+1) = p(k) + q(k)√2 with natural numbers p(k) and q(k), so that q starts with 1, 2, 5, 12. At level k the interval W(k) runs from the smaller to the larger of the two ratios p(k)/q(k) and p(k+1)/q(k+1). It is the case D = 2, a = b = 1 of the intervals of quadratic powers. Ratios are exact and are compared by value.

A sequence of intervals satisfies rate when the width at every level k has absolute value at most 2^-k. It is dyadic when it is also ordered and nested. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Nested intervals with exact widths).**

$$\operatorname{dyadic}\left(W\right) \land {(\forall k, \operatorname{width}\left(\operatorname{W}\left(k\right)\right) = \frac{1}{\operatorname{q}\left(k\right) \cdot \operatorname{q}\left(k + 1\right)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/PellIntervalStream.dyadic_with_exact_widths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The widths start with 1/2, 1/10, 1/60.

These are Omega.RatioInterval.Pell.isDyadic_pell and width_pell.

**Theorem 1.2 (Sharp bounds for the widths).**

$${(\forall k, \left(\left(\operatorname{width}\left(\operatorname{W}\left(k\right)\right) \le \frac{1}{2 \cdot 5^{k}} \land \left(\operatorname{width}\left(\operatorname{W}\left(k\right)\right) = \frac{1}{2 \cdot 5^{k}} \Leftrightarrow k \le 1\right)\right) \land \frac{1}{10 \cdot 6^{k}} \le \operatorname{width}\left(\operatorname{W}\left(k + 1\right)\right)\right) \land \left(\frac{1}{10 \cdot 6^{k}} = \operatorname{width}\left(\operatorname{W}\left(k + 1\right)\right) \Leftrightarrow k \le 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/PellIntervalStream.width_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The upper bound is attained exactly at the levels 0 and 1, the lower bound exactly at the levels 1 and 2 of W.

These are Omega.RatioInterval.Pell.width_pell_le and le_width_pell.

**Theorem 1.3 (Every fraction has left by a computable level).**

$${(\forall r, k, n, n = \operatorname{den}\left(r\right) \Rightarrow \left(\left(\left(n < \operatorname{q}\left(k\right) \Rightarrow \left(\neg {(\operatorname{mem}\left(r, \operatorname{W}\left(k\right)\right))}\right)\right) \land \left(n \le k \Rightarrow \left(\neg {(\operatorname{mem}\left(r, \operatorname{W}\left(k\right)\right))}\right)\right)\right) \land \left(3 \cdot n^{2} < 2 \cdot 5^{k} \Rightarrow \left(\neg {(\operatorname{mem}\left(r, \operatorname{W}\left(k\right)\right))}\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/PellIntervalStream.rational_leaves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here r is any fraction with positive denominator den(r), and mem says that a ratio lies between the endpoints, which are included. Since the intervals are nested, a ratio outside level k is outside every later level. The first condition reads the sequence q, the second needs no computation, and the third holds from a level on that grows only with the logarithm of n.

These are Omega.RatioInterval.Pell.not_mem_pell, not_mem_pell_of_le and not_mem_pell_of_power.

**Theorem 1.4 (The squared intervals contain two).**

$$\left(\left(\operatorname{dyadic}\left(V\right) \land {(\forall k, \left(\operatorname{lower}\left(V, k\right) = \operatorname{lower}\left(W, k + 1\right)^{2} \land \operatorname{upper}\left(V, k\right) = \operatorname{upper}\left(W, k + 1\right)^{2}\right) \land \operatorname{width}\left(\operatorname{V}\left(k\right)\right) \le \frac{3}{10 \cdot 5^{k}})}\right) \land \operatorname{overlap}\left(V, \operatorname{const}\left(2\right)\right)\right) \land \left(\neg {(\operatorname{rate}\left(W \cdot W\right))}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/PellIntervalStream.square_meets_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The interval V(k) is the product of W(k+1) with itself. The clause on overlap says that 2 lies in every V(k). The last clause says that the products of W(k) with itself, read without the shift by one level, do not have widths of at most 2^-k at every level.

These are Omega.RatioInterval.Pell.isDyadic_square, square_same, abs_width_square_le, overlap_square and square_needs_shift.

## References

- Truth anchor: `D5/S3/Arith/DiophantineApproximation/PellIntervalStream.dyadic_with_exact_widths`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/PellIntervalStream.rational_leaves`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/PellIntervalStream.square_meets_two`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/PellIntervalStream.width_bounds`
