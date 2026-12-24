# Arithmetic of interval streams

## Abstract

Interval streams compute: exact products, ring laws up to overlap, explicit moduli.

Let α be a linear ordered field; the statements on products, sums and negatives that involve no division hold over a linear ordered commutative ring. An interval stream I has endpoints lower(I, n) and upper(I, n) in α. As in the module on levelwise overlap, ordered(I) means lower(I, n) ≤ upper(I, n) for all n, nested(I) means that lower endpoints never decrease and upper endpoints never increase, keeps(I) means that every strict bound given by an endpoint holds for all endpoints of the same kind from some later level on, and overlap(I, J) means lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) for all n.

The operations act level by level. The sum adds lower endpoints and upper endpoints. The negative −I has lower endpoint −upper(I, n) and upper endpoint −lower(I, n). The product runs from the least to the greatest of the four products of an endpoint of I and an endpoint of J. The inverse has lower endpoint 1/upper(I, n) and upper endpoint 1/lower(I, n), with 1/0 = 0. The stream const(c) has all endpoints equal to c. Further, width(I, n) = upper(I, n) − lower(I, n), absWidth(I, n) is its absolute value, magnitude(I, n) is the larger of the absolute values of the two endpoints, and avoidsZero(I) means that at every level 0 < lower(I, n) or upper(I, n) < 0.

**Theorem 1.1 (Overlap respects sums, negatives and products).**

$${(\forall I, J, P, Q, \left(\operatorname{overlap}\left(I, P\right) \land \operatorname{overlap}\left(J, Q\right)\right) \Rightarrow \left(\left(\operatorname{overlap}\left(I + J, P + Q\right) \land \operatorname{overlap}\left(\operatorname{neg}\left(I\right), \operatorname{neg}\left(P\right)\right)\right) \land \operatorname{overlap}\left(I \cdot J, P \cdot Q\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.overlap_congruence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here neg(I) is −I. No order of endpoints is assumed. Overlap itself forces enough of it: if one of two overlapping intervals has its endpoints in the wrong order, then both endpoints lie in the other interval.

So at each level the points between the endpoints of I and those between the endpoints of P have a common member x, and J and Q have a common member y. The number xy lies in the product interval of I and J and in that of P and Q, and two intervals with a common member overlap.

**Theorem 1.2 (The laws of a commutative ring without a quotient).**

$$\left(\left(\left({(\forall I, J, I + J = J + I \land I \cdot J = J \cdot I)} \land {(\forall I, J, K, {(I + J)} + K = I + {(J + K)} \land {(I \cdot J)} \cdot K = I \cdot {(J \cdot K)})}\right) \land {(\forall I, \left(\operatorname{const}\left(0\right) + I = I \land \left(\operatorname{const}\left(1\right) \cdot I = I \Leftrightarrow \operatorname{ordered}\left(I\right)\right)\right) \land \left(\operatorname{overlap}\left(I + \operatorname{neg}\left(I\right), \operatorname{const}\left(0\right)\right) \Leftrightarrow \operatorname{ordered}\left(I\right)\right))}\right) \land {(\forall I, J, K, {(\forall n, \operatorname{lower}\left(I \cdot J + I \cdot K, n\right) \le \operatorname{lower}\left(I \cdot \left(J + K\right), n\right) \land \operatorname{upper}\left(I \cdot \left(J + K\right), n\right) \le \operatorname{upper}\left(I \cdot J + I \cdot K, n\right))} \land \operatorname{overlap}\left(I \cdot \left(J + K\right), I \cdot J + I \cdot K\right))}\right) \land {(\forall I, {(\forall J, K, \left(\operatorname{ordered}\left(J\right) \land \operatorname{ordered}\left(K\right)\right) \Rightarrow I \cdot \left(J + K\right) = I \cdot J + I \cdot K)} \Leftrightarrow {(\forall n, \operatorname{lower}\left(I, n\right) = \operatorname{upper}\left(I, n\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.ring_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commutativity, associativity and the law of zero are equalities of streams. The law of one and, up to overlap, the law of the negative hold exactly for the ordered streams. The last two clauses describe distributivity: the interval of I(J + K) always lies in that of IJ + IK, so the two streams overlap, and the two sides agree for all ordered J and K exactly when each interval of I is a single point. Together with the congruence above and the equivalence laws of overlap, the regular streams satisfy the laws of a commutative ring with overlap in the place of equality.

Each endpoint of (IJ)K is a product xyz of points of the three intervals, hence lies in I(JK), and the reverse inclusion is the same argument read backwards; no order of endpoints enters. An endpoint of I(J + K) is x(y + z) = xy + xz, which lies in IJ + IK. The converse of the last clause comes from J = const(1) and K = const(−1): then I(J + K) is constantly zero, while the lower endpoint of IJ + IK is the smaller minus the larger endpoint of I.

**Theorem 1.3 (Order and nesting under the operations).**

$$\left({(\forall I, J, \operatorname{ordered}\left(I \cdot J\right) \land \left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{ordered}\left(I + J\right)\right))} \land {(\forall I, \left(\operatorname{ordered}\left(I\right) \Rightarrow \operatorname{ordered}\left(\operatorname{neg}\left(I\right)\right)\right) \land \left(\operatorname{nested}\left(I\right) \Rightarrow \left(\operatorname{nested}\left(\operatorname{neg}\left(I\right)\right) \land \left(\operatorname{ordered}\left(I\right) \Rightarrow {(\forall n, m, n \le m \Rightarrow \operatorname{magnitude}\left(I, m\right) \le \operatorname{magnitude}\left(I, n\right))}\right)\right)\right))}\right) \land {(\forall I, J, \left(\operatorname{nested}\left(I\right) \land \operatorname{nested}\left(J\right)\right) \Rightarrow \left(\operatorname{nested}\left(I + J\right) \land \left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{nested}\left(I \cdot J\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.nesting_preserved` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A product is ordered whatever its factors are, because it runs from a least to a greatest number. For ordered nested factors, later intervals lie inside earlier ones, so their products do too. The clause on magnitudes says that the magnitude at level 0 bounds all later ones.

**Theorem 1.4 (The exact width of a product).**

$${(\forall I, J, n, \operatorname{width}\left(I \cdot J, n\right) = \operatorname{max}\left(\operatorname{magnitude}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right), \operatorname{magnitude}\left(J, n\right) \cdot \operatorname{absWidth}\left(I, n\right), \operatorname{magnitude}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right) + \operatorname{magnitude}\left(J, n\right) \cdot \operatorname{absWidth}\left(I, n\right) - \operatorname{absWidth}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.width_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The formula holds for all streams. In particular the width of IJ is at most magnitude(I) absWidth(J) + magnitude(J) absWidth(I), and at least each of the two terms. The Lean statement takes the maximum of the first two terms first. For two copies of [−1, 1] the three terms are 2, 2 and 0 and the width is 2; for two copies of [1, 2] they are 2, 2 and 3 and the width is 3.

Let a, b be the endpoints of I and c, d those of J. The width is the largest difference of two of the products ac, ad, bc, bd. Products with a common factor differ by an endpoint times the width of the other interval, which gives the first two terms. For the opposite pairs, 2(bd − ac) = (b − a)(c + d) + (a + b)(d − c) and 2(bc − ad) = (b − a)(c + d) − (a + b)(d − c), so the larger absolute value of the two differences is half of |b − a| |c + d| + |a + b| |d − c|. Since |a + b| + |b − a| is twice the larger of |a| and |b|, this is the third term.

**Theorem 1.5 (The product interval contains nothing but products).**

$${(\forall I, J, n, z, \left(\operatorname{lower}\left(I \cdot J, n\right) \le z \land z \le \operatorname{upper}\left(I \cdot J, n\right)\right) \Leftrightarrow {(\exists x, y, \left(x \in \operatorname{between}\left(\operatorname{lower}\left(I, n\right), \operatorname{upper}\left(I, n\right)\right) \land y \in \operatorname{between}\left(\operatorname{lower}\left(J, n\right), \operatorname{upper}\left(J, n\right)\right)\right) \land x \cdot y = z)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.product_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here α is a linear ordered field and between(a, b) is the closed interval whose endpoints are a and b in either order. The Lean statement is the equality of the product interval with the pointwise product of the two sets.

One inclusion holds over ordered rings. For the other, walk around the four corners of the box: along an edge one factor is fixed, so by division every number between the products at the two ends of the edge is attained. If z lay between no two neighbouring corner products, it would be strictly below all four of them or strictly above all four. No completeness of α is used. Over the integers the statement fails: [2, 2] times [0, 1] is [0, 2], but 1 is not a product. This example is not formalized here.

**Theorem 1.6 (Explicit moduli).**

$${(\forall I, J, mu, nu, \left(\operatorname{modulus}\left(mu, I\right) \land \operatorname{modulus}\left(nu, J\right)\right) \Rightarrow \left(\left({(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(\operatorname{mu}\left(\frac{e}{2}\right), \operatorname{nu}\left(\frac{e}{2}\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(I + J, n\right) \le e)})} \land {(\forall A, B, {(\forall n, \operatorname{magnitude}\left(I, n\right) \le A \land \operatorname{magnitude}\left(J, n\right) \le B)} \Rightarrow {(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(\operatorname{mu}\left(\frac{e}{2 \cdot B}\right), \operatorname{nu}\left(\frac{e}{2 \cdot A}\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(I \cdot J, n\right) \le e)})})}\right) \land {(\forall d, N, \left(0 < d \land {(\forall n, N \le n \Rightarrow \left(d \le \left|\operatorname{lower}\left(I, n\right)\right| \land d \le \left|\operatorname{upper}\left(I, n\right)\right|\right))}\right) \Rightarrow {(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(N, \operatorname{mu}\left(d \cdot d \cdot e\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(\operatorname{inverse}\left(I\right), n\right) \le e)})})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.explicit_moduli` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here modulus(μ, I) says that for every e > 0 and every level n ≥ μ(e) the absolute width of I is at most e. The sum, the product and the inverse of streams with moduli μ and ν have the displayed moduli; mu and nu are written for μ and ν. The numbers A and B bound the magnitudes of I and J at all levels. For nested ordered streams the magnitudes at level 0 do so, by the result on nesting. When A or B is zero, division by zero gives the argument 0; the bound still holds, because a stream of magnitude zero contributes no width.

For a product the width formula leaves magnitude(I) absWidth(J) + magnitude(J) absWidth(I), and each term is at most e/2. For an inverse the width is width(I, n)/(lower(I, n) upper(I, n)), and the denominator has absolute value at least d². Only the size of the endpoints matters here; if they have opposite signs, the inverse has its endpoints in the wrong order but its absolute width obeys the same bound.

The bound on the magnitudes cannot be omitted. Over the rationals, the intervals [n, n] have width zero and the intervals [0, 1/(n + 1)] shrink, but their product [0, n/(n + 1)] does not. This example is not formalized here.

**Theorem 1.7 (Kept bounds under the operations).**

$${(\forall I, \operatorname{keeps}\left(I\right) \Rightarrow \operatorname{keeps}\left(\operatorname{neg}\left(I\right)\right))} \land {(\forall I, J, \left(\operatorname{keeps}\left(I\right) \land \operatorname{keeps}\left(J\right)\right) \Rightarrow \left(\operatorname{keeps}\left(I + J\right) \land \left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{keeps}\left(I \cdot J\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.bounds_preserved` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keeping bounds is the condition under which overlap is transitive through a shrinking stream, so this result keeps computations inside the class where overlap is an equivalence relation.

For a product, let t lie strictly below the lower endpoint of IJ at level n. Then t also lies strictly below all products of points of two slightly larger intervals, and the kept bounds place all later endpoints of I and J in these larger intervals. The upper endpoint follows from the lower one by −(IJ) = (−I)J.

**Theorem 1.8 (The order of endpoints cannot be omitted for products).**

$${(\forall x, y, x < y \Rightarrow {(\exists I, \left(\left(\left(\left(\operatorname{lower}\left(I, 0\right) = y \land \operatorname{upper}\left(I, 0\right) = x\right) \land \operatorname{nested}\left(I\right)\right) \land \operatorname{keeps}\left(I\right)\right) \land \left(\neg \operatorname{nested}\left(\operatorname{const}\left(1\right) \cdot I\right)\right)\right) \land \left(\neg \operatorname{keeps}\left(\operatorname{const}\left(1\right) \cdot I\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.order_not_removable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every interval with its endpoints in the wrong order starts such a stream: take lower endpoint y + 1 and upper endpoint x − 1 at all later levels. The product with const(1) puts the endpoints in order, so its intervals grow from [x, y] to [x − 1, y + 1].

**Theorem 1.9 (Laws of the inverse).**

$$\left({(\forall I, \left(\operatorname{ordered}\left(I\right) \Rightarrow \left(\operatorname{ordered}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow {(\forall n, {(0 < \operatorname{lower}\left(I, n\right) \lor \operatorname{upper}\left(I, n\right) < 0)} \lor {(\operatorname{lower}\left(I, n\right) = 0 \land \operatorname{upper}\left(I, n\right) = 0)})}\right)\right) \land \left(\operatorname{overlap}\left(I \cdot \operatorname{inverse}\left(I\right), \operatorname{const}\left(1\right)\right) \Leftrightarrow {(\forall n, \neg {(\operatorname{lower}\left(I, n\right) = 0 \land \operatorname{upper}\left(I, n\right) = 0)})}\right))} \land {(\forall I, J, \left(\operatorname{avoidsZero}\left(I\right) \land \operatorname{avoidsZero}\left(J\right)\right) \Rightarrow \left(\left(\operatorname{overlap}\left(I, J\right) \Rightarrow \operatorname{overlap}\left(\operatorname{inverse}\left(I\right), \operatorname{inverse}\left(J\right)\right)\right) \land \left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \land \operatorname{overlap}\left(\operatorname{inverse}\left(I\right), \operatorname{inverse}\left(J\right)\right)\right) \Rightarrow \operatorname{overlap}\left(I, J\right)\right)\right))}\right) \land {(\forall I, \left(\operatorname{avoidsZero}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \Rightarrow \left(\left(\operatorname{nested}\left(I\right) \Rightarrow \operatorname{nested}\left(\operatorname{inverse}\left(I\right)\right)\right) \land \left(\operatorname{keeps}\left(I\right) \Rightarrow \operatorname{keeps}\left(\operatorname{inverse}\left(I\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.inverse_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A stream that avoids zero only from some level on is covered by dropping the earlier levels. For streams that avoid zero, overlapping intervals lie on the same side of zero, and taking reciprocals reverses the order there.

Avoiding zero cannot be omitted from the congruence. An ordered stream overlaps itself; by the first clause, its inverse overlaps itself only if every interval lies on one side of zero or is [0, 0].

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.bounds_preserved`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.explicit_moduli`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.inverse_laws`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.nesting_preserved`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.order_not_removable`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.overlap_congruence`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.product_range`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.ring_laws`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.width_mul`
- Dependency: [D5/S3/Analysis/IntervalStreams/LevelwiseOverlap](LevelwiseOverlap.md)
