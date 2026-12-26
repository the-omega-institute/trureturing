# Arithmetic of rational interval streams

## Abstract

Interval-stream sums, negatives and products over exact ratios: laws, bounds, moduli.

Endpoints are exact finite ratios: an integer numerator over a positive natural denominator. Equality and order compare ratios by value, so an equation between streams says that lower endpoints and upper endpoints agree as ratios at every level. An interval stream I has endpoints lower(I, n) and upper(I, n), in either order unless a statement says otherwise. As in the module on levelwise overlap, ordered(I) means lower(I, n) ≤ upper(I, n) for all n, nested(I) means that lower endpoints never decrease and upper endpoints never increase, keeps(I) means that every strict bound given by an endpoint holds for all endpoints of the same kind from some later level on, and overlap(I, J) means lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) for all n.

The operations act level by level. The sum adds lower endpoints and upper endpoints. The negative neg(I) has lower endpoint −upper(I, n) and upper endpoint −lower(I, n). The product runs from the least to the greatest of the four products of an endpoint of I and an endpoint of J. The stream const(c) has all endpoints equal to c. Further, width(I, n) = upper(I, n) − lower(I, n), absWidth(I, n) is its absolute value, and magnitude(I, n) is the larger of the absolute values of the two endpoints.

The mathematics belongs to OmegaMath, which proves each law for one interval or one sequence of intervals of exact ratios. The theorems below apply those proofs. The module on the arithmetic of interval streams states the same laws for linear ordered rings and fields.

**Theorem 1.1 (Overlap respects sums, negatives and products).**

$${(\forall I, J, \operatorname{overlap}\left(\operatorname{neg}\left(I\right), \operatorname{neg}\left(J\right)\right) \Leftrightarrow \operatorname{overlap}\left(I, J\right))} \land {(\forall I, J, P, Q, \left(\operatorname{overlap}\left(I, P\right) \land \operatorname{overlap}\left(J, Q\right)\right) \Rightarrow \left(\operatorname{overlap}\left(I + J, P + Q\right) \land \operatorname{overlap}\left(I \cdot J, P \cdot Q\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.overlap_congruence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No order of endpoints is assumed.

This theorem applies Omega.RatioInterval.overlap_neg_iff, overlap_add and overlap_mul at each level.

**Theorem 1.2 (Laws of addition and multiplication without a quotient).**

$$\left({(\forall I, J, \left(I + J = J + I \land I \cdot J = J \cdot I\right) \land \operatorname{neg}\left(I\right) \cdot J = \operatorname{neg}\left(I \cdot J\right))} \land {(\forall I, J, K, {(I + J)} + K = I + {(J + K)} \land {(I \cdot J)} \cdot K = I \cdot {(J \cdot K)})}\right) \land {(\forall I, \left(\left(\operatorname{const}\left(0\right) + I = I \land \operatorname{const}\left(0\right) \cdot I = \operatorname{const}\left(0\right)\right) \land \left(\operatorname{const}\left(1\right) \cdot I = I \Leftrightarrow \operatorname{ordered}\left(I\right)\right)\right) \land \left(\operatorname{overlap}\left(I + \operatorname{neg}\left(I\right), \operatorname{const}\left(0\right)\right) \Leftrightarrow \operatorname{ordered}\left(I\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.ring_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commutativity, associativity, the two laws of zero and the rule for the negative of a product hold for all streams. The law of one and, up to overlap, the law of the negative hold exactly for the ordered streams.

This theorem applies Omega.RatioInterval.add_comm, mul_comm, neg_mul, add_assoc, mul_assoc, zero_add, zero_mul, one_mul_iff and overlap_add_neg_iff at each level.

**Theorem 1.3 (Distributivity is an inclusion).**

$${(\forall I, J, K, {(\forall n, \operatorname{lower}\left(I \cdot J + I \cdot K, n\right) \le \operatorname{lower}\left(I \cdot \left(J + K\right), n\right) \land \operatorname{upper}\left(I \cdot \left(J + K\right), n\right) \le \operatorname{upper}\left(I \cdot J + I \cdot K, n\right))} \land \operatorname{overlap}\left(I \cdot \left(J + K\right), I \cdot J + I \cdot K\right))} \land {(\forall I, {{(\forall J, K, \left(\operatorname{ordered}\left(J\right) \land \operatorname{ordered}\left(K\right)\right) \Rightarrow I \cdot \left(J + K\right) = I \cdot J + I \cdot K)}} \Leftrightarrow {(\forall n, \operatorname{lower}\left(I, n\right) = \operatorname{upper}\left(I, n\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.distributivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The endpoints of I(J + K) lie between those of IJ + IK, so the two streams overlap. The two sides agree for all ordered J and K exactly when the two endpoints of I are equal at every level.

This theorem applies Omega.RatioInterval.mul_add_inside, overlap_mul_add and mul_add_same_iff at each level. For the last clause, the hypothesis on streams is used at constant streams J and K.

**Theorem 1.4 (Order, nesting and kept bounds under the operations).**

$${(\forall I, \left(\left(\left(\operatorname{ordered}\left(\operatorname{neg}\left(I\right)\right) \Leftrightarrow \operatorname{ordered}\left(I\right)\right) \land \left(\operatorname{nested}\left(\operatorname{neg}\left(I\right)\right) \Leftrightarrow \operatorname{nested}\left(I\right)\right)\right) \land \left(\operatorname{keeps}\left(\operatorname{neg}\left(I\right)\right) \Leftrightarrow \operatorname{keeps}\left(I\right)\right)\right) \land \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \Rightarrow {(\forall n, m, n \le m \Rightarrow \operatorname{magnitude}\left(I, m\right) \le \operatorname{magnitude}\left(I, n\right))}\right))} \land {(\forall I, J, \left(\left(\left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{ordered}\left(I + J\right)\right) \land \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{nested}\left(J\right)\right) \Rightarrow \operatorname{nested}\left(I + J\right)\right)\right) \land \left(\left(\operatorname{keeps}\left(I\right) \land \operatorname{keeps}\left(J\right)\right) \Rightarrow \operatorname{keeps}\left(I + J\right)\right)\right) \land \operatorname{ordered}\left(I \cdot J\right)\right) \land \left(\left(\left(\left(\operatorname{nested}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \land \operatorname{nested}\left(J\right)\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{nested}\left(I \cdot J\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.structure_preserved` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A product is ordered whatever its factors are. The clause on magnitudes says that the magnitude at level 0 of a nested ordered stream bounds all later ones.

At each level this theorem applies Omega.RatioInterval.ordered_neg_iff, inside_neg_iff, magnitude_le_of_inside, ordered_add, inside_add, ordered_mul and mul_inside. The clauses on kept bounds are Omega.RatioInterval.Sequence.keeps_neg_iff and keeps_add.

**Theorem 1.5 (A product keeps its bounds).**

$${(\forall I, J, \left(\left(\left(\operatorname{keeps}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \land \operatorname{keeps}\left(J\right)\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{keeps}\left(I \cdot J\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.product_keeps_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the module on levelwise overlap, keeping bounds is a sufficient condition on the outer streams for overlap to be transitive through a middle stream that traps no gap. Products of ordered streams that keep their bounds satisfy that condition again.

This is the direct application of Omega.RatioInterval.Sequence.keeps_mul to the levels of I and J.

**Theorem 1.6 (The order of endpoints cannot be omitted for products).**

$${(\forall x, y, x < y \Rightarrow {(\exists I, \left(\left(\left(\left(\operatorname{lower}\left(I, 0\right) = y \land \operatorname{upper}\left(I, 0\right) = x\right) \land \operatorname{nested}\left(I\right)\right) \land \operatorname{keeps}\left(I\right)\right) \land \left(\neg \operatorname{nested}\left(\operatorname{const}\left(1\right) \cdot I\right)\right)\right) \land \left(\neg \operatorname{keeps}\left(\operatorname{const}\left(1\right) \cdot I\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.order_not_removable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every interval with its endpoints in the wrong order starts such a stream. The first two equations hold for the ratios as written, numerator and denominator included.

This is Omega.RatioInterval.Sequence.exists_nested_mul_not_keeps, with its sequence of intervals read as a stream.

**Theorem 1.7 (The exact size of a product).**

$${(\forall I, J, n, \operatorname{magnitude}\left(I \cdot J, n\right) = \operatorname{magnitude}\left(I, n\right) \cdot \operatorname{magnitude}\left(J, n\right) \land \operatorname{width}\left(I \cdot J, n\right) = \operatorname{max}\left(\operatorname{magnitude}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right), \operatorname{magnitude}\left(J, n\right) \cdot \operatorname{absWidth}\left(I, n\right), \operatorname{magnitude}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right) + \operatorname{magnitude}\left(J, n\right) \cdot \operatorname{absWidth}\left(I, n\right) - \operatorname{absWidth}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.magnitude_width_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both formulas hold for all streams. The Lean statement takes the maximum of the first two terms first. For two copies of [−1, 1] the three terms are 2, 2 and 0 and the width is 2; for two copies of [1, 2] they are 2, 2 and 3 and the width is 3.

This theorem applies Omega.RatioInterval.magnitude_mul and width_mul at each level.

**Theorem 1.8 (The product interval contains nothing but products).**

$${(\forall I, J, n, z, \left(\operatorname{lower}\left(I \cdot J, n\right) \le z \land z \le \operatorname{upper}\left(I \cdot J, n\right)\right) \Leftrightarrow {(\exists x, y, \left(x \in \operatorname{between}\left(\operatorname{lower}\left(I, n\right), \operatorname{upper}\left(I, n\right)\right) \land y \in \operatorname{between}\left(\operatorname{lower}\left(J, n\right), \operatorname{upper}\left(J, n\right)\right)\right) \land x \cdot y = z)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.product_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here between(a, b) is the set of ratios from the smaller to the larger of a and b. No completeness is used.

This is the direct application of Omega.RatioInterval.mul_range to the intervals at level n.

**Theorem 1.9 (Explicit moduli of sums and products).**

$${(\forall I, J, mu, nu, \left(\operatorname{modulus}\left(mu, I\right) \land \operatorname{modulus}\left(nu, J\right)\right) \Rightarrow \left({(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(\operatorname{mu}\left(\frac{e}{2}\right), \operatorname{nu}\left(\frac{e}{2}\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(I + J, n\right) \le e)})} \land {(\forall A, B, {(\forall n, \operatorname{magnitude}\left(I, n\right) \le A \land \operatorname{magnitude}\left(J, n\right) \le B)} \Rightarrow {(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(\operatorname{mu}\left(\frac{e}{2 \cdot B}\right), \operatorname{nu}\left(\frac{e}{2 \cdot A}\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(I \cdot J, n\right) \le e)})})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalArithmetic.explicit_moduli` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here modulus(μ, I) says that for every ratio e > 0 and every level n ≥ μ(e) the absolute width of I is at most e; mu and nu are written for μ and ν. The numbers A and B bound the magnitudes of I and J at all levels. The reciprocal of zero is zero, so mu is read at 0 when B is zero, nu is read at 0 when A is zero, and the bound still holds.

The two clauses are Omega.RatioInterval.Sequence.modulus_add and modulus_mul.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.distributivity`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.explicit_moduli`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.magnitude_width_mul`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.order_not_removable`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.overlap_congruence`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.product_keeps_bounds`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.product_range`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.ring_laws`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalArithmetic.structure_preserved`
- Dependency: [D5/S3/Analysis/IntervalStreams/LevelwiseOverlap](LevelwiseOverlap.md)
