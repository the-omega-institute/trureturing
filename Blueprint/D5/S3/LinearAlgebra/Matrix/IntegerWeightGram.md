# Bounded integer weights for two readings

## Abstract

Exact criteria over any linearly ordered commutative ring for the form (p + q)² + h² + 2 h (p a + q b) to be nonnegative at all integer weights within given bounds.

The readings a, b, x and y and the difference d lie in an ordered ring. The weights p, q and h and the bounds B, P and Q are integers, and an integer is also read as an element of the ring.

Three points with the entry 1 between the first two and the two readings between these points and the third one have the form (p + q)² + h² + 2h(pa + qb) at the weights p, q, h.

An ordered ring means a linearly ordered commutative ring. It is given by its operations, a relation that plays the part of equality and up to which the laws hold, and an order. The integers and the exact finite ratios, compared by value, are examples.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (One bound for all three weights).**

$${(\forall B, a, b, 0 < B \Rightarrow \left({(\forall p, q, h, \left(\left(\left|p\right| \le B \land \left|q\right| \le B\right) \land \left|h\right| \le B\right) \Rightarrow 0 \le \left(p + q\right)^{2} + h^{2} + 2 \cdot h \cdot \left(p \cdot a + q \cdot b\right))} \Leftrightarrow \left(\left(2 \cdot B \cdot \left|a - b\right| \le 1 \land B \cdot \left|a - b\right| \le 1 - \operatorname{min}\left(a, b\right)\right) \land B \cdot \left|a - b\right| \le 1 + \operatorname{max}\left(a, b\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/IntegerWeightGram.equal_bound_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The absolute value, the minimum and the maximum are taken in the ordered ring.

This is Omega.OrderedRingOps.integer_gram_nonneg_iff.

**Theorem 1.2 (The differences that remain possible).**

$${(\forall B, d, 0 < B \Rightarrow \left({(\exists a, b, \left(\left(\left(\left(0 \le a \land a \le 1\right) \land 0 \le b\right) \land b \le 1\right) \land \left|a - b\right| = d\right) \land {(\forall p, q, h, \left(\left(\left|p\right| \le B \land \left|q\right| \le B\right) \land \left|h\right| \le B\right) \Rightarrow 0 \le \left(p + q\right)^{2} + h^{2} + 2 \cdot h \cdot \left(p \cdot a + q \cdot b\right))})} \Leftrightarrow \left(0 \le d \land 2 \cdot B \cdot d \le 1\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/IntegerWeightGram.equal_bound_difference_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every difference allowed by the bound occurs for two readings between zero and one.

This is Omega.OrderedRingOps.exists_integer_gram_gap_iff.

**Theorem 1.3 (A separate bound for each reading).**

$${(\forall P, Q, x, y, \left(\left(\left(0 \le P \land 0 \le Q\right) \land 1 \le P + Q\right) \land y \le x\right) \Rightarrow \left({(\forall p, q, h, \left(\left|p\right| \le P \land \left|q\right| \le Q\right) \Rightarrow 0 \le \left(p + q\right)^{2} + h^{2} + 2 \cdot h \cdot \left(p \cdot x + q \cdot y\right))} \Leftrightarrow \left(\left(2 \cdot \operatorname{min}\left(P, Q\right) \cdot \left(x - y\right) \le 1 \land \operatorname{min}\left(P, Q + 1\right) \cdot \left(x - y\right) \le 1 - y\right) \land \operatorname{min}\left(Q, P + 1\right) \cdot \left(x - y\right) \le 1 + x\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/IntegerWeightGram.separate_bounds_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weight h has no bound. One of the two bounds P and Q may be zero.

This is Omega.OrderedRingOps.integer_gram_unequal_cap_nonneg_iff.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/IntegerWeightGram.equal_bound_difference_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/IntegerWeightGram.equal_bound_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/IntegerWeightGram.separate_bounds_iff`
