# Arithmetic of interval streams

## Abstract

Interval streams compute: exact products, ring laws up to overlap, explicit moduli.

Let α be a commutative ring with a compatible linear order; the order need not be strict, so products of positive elements may vanish. The results on congruence, the laws of addition and multiplication, distributivity, preserved structure, the order of endpoints and the size of a product hold at this generality. The last three results, on the range of a product, on moduli and on the kept bounds of a product, are stated for linear ordered fields. An interval stream I has endpoints lower(I, n) and upper(I, n) in α. As in the module on levelwise overlap, ordered(I) means lower(I, n) ≤ upper(I, n) for all n, nested(I) means that lower endpoints never decrease and upper endpoints never increase, keeps(I) means that every strict bound given by an endpoint holds for all endpoints of the same kind from some later level on, and overlap(I, J) means lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) for all n.

The operations act level by level. The sum adds lower endpoints and upper endpoints. The negative neg(I) has lower endpoint −upper(I, n) and upper endpoint −lower(I, n). The product runs from the least to the greatest of the four products of an endpoint of I and an endpoint of J. The stream const(c) has all endpoints equal to c. Further, width(I, n) = upper(I, n) − lower(I, n), absWidth(I, n) is its absolute value, and magnitude(I, n) is the larger of the absolute values of the two endpoints.

**Theorem 1.1 (Overlap respects sums, negatives and products).**

$${(\forall I, J, \operatorname{overlap}\left(\operatorname{neg}\left(I\right), \operatorname{neg}\left(J\right)\right) \Leftrightarrow \operatorname{overlap}\left(I, J\right))} \land {(\forall I, J, P, Q, \left(\operatorname{overlap}\left(I, P\right) \land \operatorname{overlap}\left(J, Q\right)\right) \Rightarrow \left(\operatorname{overlap}\left(I + J, P + Q\right) \land \operatorname{overlap}\left(I \cdot J, P \cdot Q\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.overlap_congruence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No order of endpoints is assumed. Overlap itself forces enough of it: if one of two overlapping intervals has its endpoints in the wrong order, then both endpoints lie in the other interval.

So at each level the points between the endpoints of I and those between the endpoints of P have a common member x, and J and Q have a common member y. The number xy lies in the product interval of I and J and in that of P and Q, and two intervals with a common member overlap.

**Theorem 1.2 (Laws of addition and multiplication without a quotient).**

$$\left({(\forall I, J, \left(I + J = J + I \land I \cdot J = J \cdot I\right) \land \operatorname{neg}\left(I\right) \cdot J = \operatorname{neg}\left(I \cdot J\right))} \land {(\forall I, J, K, {(I + J)} + K = I + {(J + K)} \land {(I \cdot J)} \cdot K = I \cdot {(J \cdot K)})}\right) \land {(\forall I, \left(\left(\operatorname{const}\left(0\right) + I = I \land \operatorname{const}\left(0\right) \cdot I = \operatorname{const}\left(0\right)\right) \land \left(\operatorname{const}\left(1\right) \cdot I = I \Leftrightarrow \operatorname{ordered}\left(I\right)\right)\right) \land \left(\operatorname{overlap}\left(I + \operatorname{neg}\left(I\right), \operatorname{const}\left(0\right)\right) \Leftrightarrow \operatorname{ordered}\left(I\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.ring_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Commutativity, associativity, the two laws of zero and the rule for the negative of a product are equalities of streams. The law of one and, up to overlap, the law of the negative hold exactly for the ordered streams.

Each endpoint of (IJ)K is a product xyz of points of the three intervals, hence lies in I(JK), and the reverse inclusion is the same argument read backwards; no order of endpoints enters.

**Theorem 1.3 (Distributivity is an inclusion).**

$${(\forall I, J, K, {(\forall n, \operatorname{lower}\left(I \cdot J + I \cdot K, n\right) \le \operatorname{lower}\left(I \cdot \left(J + K\right), n\right) \land \operatorname{upper}\left(I \cdot \left(J + K\right), n\right) \le \operatorname{upper}\left(I \cdot J + I \cdot K, n\right))} \land \operatorname{overlap}\left(I \cdot \left(J + K\right), I \cdot J + I \cdot K\right))} \land {(\forall I, {{(\forall J, K, \left(\operatorname{ordered}\left(J\right) \land \operatorname{ordered}\left(K\right)\right) \Rightarrow I \cdot \left(J + K\right) = I \cdot J + I \cdot K)}} \Leftrightarrow {(\forall n, \operatorname{lower}\left(I, n\right) = \operatorname{upper}\left(I, n\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.distributivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The interval of I(J + K) always lies in that of IJ + IK, so the two streams overlap. The two sides agree for all ordered J and K exactly when each interval of I is a single point.

An endpoint of I(J + K) is x(y + z) = xy + xz, which lies in IJ + IK. The converse of the last clause comes from J = const(1) and K = const(−1): then I(J + K) is constantly zero, while the lower endpoint of IJ + IK is the smaller minus the larger endpoint of I. The order of J and K is needed there: with I = const(1), J = [0, 1] and K with lower endpoint 1 and upper endpoint 0, the left side is [1, 1] and the right side is [0, 2]. This example is not formalized here.

**Theorem 1.4 (Order, nesting and kept bounds under the operations).**

$${(\forall I, \left(\left(\left(\operatorname{ordered}\left(\operatorname{neg}\left(I\right)\right) \Leftrightarrow \operatorname{ordered}\left(I\right)\right) \land \left(\operatorname{nested}\left(\operatorname{neg}\left(I\right)\right) \Leftrightarrow \operatorname{nested}\left(I\right)\right)\right) \land \left(\operatorname{keeps}\left(\operatorname{neg}\left(I\right)\right) \Leftrightarrow \operatorname{keeps}\left(I\right)\right)\right) \land \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \Rightarrow {(\forall n, m, n \le m \Rightarrow \operatorname{magnitude}\left(I, m\right) \le \operatorname{magnitude}\left(I, n\right))}\right))} \land {(\forall I, J, \left(\left(\left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{ordered}\left(I + J\right)\right) \land \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{nested}\left(J\right)\right) \Rightarrow \operatorname{nested}\left(I + J\right)\right)\right) \land \left(\left(\operatorname{keeps}\left(I\right) \land \operatorname{keeps}\left(J\right)\right) \Rightarrow \operatorname{keeps}\left(I + J\right)\right)\right) \land \operatorname{ordered}\left(I \cdot J\right)\right) \land \left(\left(\left(\left(\operatorname{nested}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \land \operatorname{nested}\left(J\right)\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{nested}\left(I \cdot J\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.structure_preserved` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A product is ordered whatever its factors are, because it runs from a least to a greatest number. For ordered nested factors, later intervals lie inside earlier ones, so their products do too. The clause on magnitudes says that the magnitude at level 0 bounds all later ones.

For the kept bounds of a sum, let x lie strictly below a + b, where a and b are the lower endpoints at level n, and put g = a + b − x. If some e lies strictly between 0 and g, the later endpoints eventually exceed a − e and b − (g − e), and their sum exceeds x. If there is no such e, an endpoint above a − g is at least a, and the sum again exceeds x. So no division is needed.

**Theorem 1.5 (The order of endpoints cannot be omitted for products).**

$${(\forall x, y, x < y \Rightarrow {(\exists I, \left(\left(\left(\left(\operatorname{lower}\left(I, 0\right) = y \land \operatorname{upper}\left(I, 0\right) = x\right) \land \operatorname{nested}\left(I\right)\right) \land \operatorname{keeps}\left(I\right)\right) \land \left(\neg \operatorname{nested}\left(\operatorname{const}\left(1\right) \cdot I\right)\right)\right) \land \left(\neg \operatorname{keeps}\left(\operatorname{const}\left(1\right) \cdot I\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.order_not_removable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every interval with its endpoints in the wrong order starts such a stream: take lower endpoint y + 1 and upper endpoint x − 1 at all later levels. The product with const(1) puts the endpoints in order, so its intervals grow from [x, y] to [x − 1, y + 1].

**Theorem 1.6 (The exact size of a product).**

$${(\forall I, J, n, \operatorname{magnitude}\left(I \cdot J, n\right) = \operatorname{magnitude}\left(I, n\right) \cdot \operatorname{magnitude}\left(J, n\right) \land \operatorname{width}\left(I \cdot J, n\right) = \operatorname{max}\left(\operatorname{magnitude}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right), \operatorname{magnitude}\left(J, n\right) \cdot \operatorname{absWidth}\left(I, n\right), \operatorname{magnitude}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right) + \operatorname{magnitude}\left(J, n\right) \cdot \operatorname{absWidth}\left(I, n\right) - \operatorname{absWidth}\left(I, n\right) \cdot \operatorname{absWidth}\left(J, n\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.magnitude_width_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both formulas hold for all streams. In particular the width of IJ is at most magnitude(I) absWidth(J) + magnitude(J) absWidth(I), and at least each of the two terms. The Lean statement takes the maximum of the first two terms first. For two copies of [−1, 1] the three terms are 2, 2 and 0 and the width is 2; for two copies of [1, 2] they are 2, 2 and 3 and the width is 3.

Let a, b be the endpoints of I and c, d those of J. The width is the largest difference of two of the products ac, ad, bc, bd. Products with a common factor differ by an endpoint times the width of the other interval, which gives the first two terms. For the opposite pairs, 2(bd − ac) = (b − a)(c + d) + (a + b)(d − c) and 2(bc − ad) = (b − a)(c + d) − (a + b)(d − c), so the larger absolute value of the two differences is half of |b − a| |c + d| + |a + b| |d − c|. Since |a + b| + |b − a| is twice the larger of |a| and |b|, this is the third term.

**Theorem 1.7 (The product interval contains nothing but products).**

$${(\forall I, J, n, z, \left(\operatorname{lower}\left(I \cdot J, n\right) \le z \land z \le \operatorname{upper}\left(I \cdot J, n\right)\right) \Leftrightarrow {(\exists x, y, \left(x \in \operatorname{between}\left(\operatorname{lower}\left(I, n\right), \operatorname{upper}\left(I, n\right)\right) \land y \in \operatorname{between}\left(\operatorname{lower}\left(J, n\right), \operatorname{upper}\left(J, n\right)\right)\right) \land x \cdot y = z)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.product_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here α is a linear ordered field and between(a, b) is the closed interval whose endpoints are a and b in either order. The Lean statement is the equality of the product interval with the pointwise product of the two sets.

One inclusion holds over ordered rings. For the other, walk around the four corners of the box: along an edge one factor is fixed, so by division every number between the products at the two ends of the edge is attained. If z lay between no two neighbouring corner products, it would be strictly below all four of them or strictly above all four. No completeness of α is used. Over the integers the statement fails: [2, 2] times [0, 1] is [0, 2], but 1 is not a product. This example is not formalized here.

**Theorem 1.8 (Explicit moduli of sums and products).**

$${(\forall I, J, mu, nu, \left(\operatorname{modulus}\left(mu, I\right) \land \operatorname{modulus}\left(nu, J\right)\right) \Rightarrow \left({(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(\operatorname{mu}\left(\frac{e}{2}\right), \operatorname{nu}\left(\frac{e}{2}\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(I + J, n\right) \le e)})} \land {(\forall A, B, {(\forall n, \operatorname{magnitude}\left(I, n\right) \le A \land \operatorname{magnitude}\left(J, n\right) \le B)} \Rightarrow {(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(\operatorname{mu}\left(\frac{e}{2 \cdot B}\right), \operatorname{nu}\left(\frac{e}{2 \cdot A}\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(I \cdot J, n\right) \le e)})})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.explicit_moduli` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here α is a linear ordered field, and modulus(μ, I) says that for every e > 0 and every level n ≥ μ(e) the absolute width of I is at most e. The sum and the product of streams with moduli μ and ν have the displayed moduli; mu and nu are written for μ and ν. The numbers A and B bound the magnitudes of I and J at all levels. For nested ordered streams the magnitudes at level 0 do so, by the result on preserved structure. When A or B is zero, division by zero gives the argument 0; the bound still holds, because a stream of magnitude zero contributes no width.

For a product the width formula leaves magnitude(I) absWidth(J) + magnitude(J) absWidth(I), and each term is at most e/2. Since magnitudes multiply, AB bounds the magnitude of IJ, so the rule can be applied again to products of several streams.

The bound on the magnitudes cannot be omitted. Over the rationals, the intervals [n, n] have width zero and the intervals [0, 1/(n + 1)] shrink, but their product [0, n/(n + 1)] does not. This example is not formalized here.

**Theorem 1.9 (A product keeps its bounds).**

$${(\forall I, J, \left(\left(\left(\operatorname{keeps}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \land \operatorname{keeps}\left(J\right)\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \operatorname{keeps}\left(I \cdot J\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Arithmetic.product_keeps_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here α is a linear ordered field. In the module on levelwise overlap, keeping bounds is a sufficient condition on the outer streams for overlap to be transitive through a middle stream that traps no gap. This result shows that products of ordered streams satisfy that condition again.

Let t lie strictly below the lower endpoint of IJ at level n. Then t also lies strictly below all products of points of two slightly larger intervals, and the kept bounds place all later endpoints of I and J in these larger intervals. The upper endpoint follows from the lower one by −(IJ) = (−I)J.

The field cannot be replaced by an ordered ring. Take the polynomials in X over the rationals, ordered so that X exceeds every rational. Let I be [1, 1] at level zero and [1 − 1/m, 1] at level m ≥ 1, and let J be constantly [X, X]. Both are ordered and keep their bounds, since every element below 1 is below some 1 − 1/m. The product has lower endpoint X at level zero and X − X/m at level m, which lies below X − 1. This example is not formalized here.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.distributivity`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.explicit_moduli`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.magnitude_width_mul`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.order_not_removable`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.overlap_congruence`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.product_keeps_bounds`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.product_range`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.ring_laws`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Arithmetic.structure_preserved`
- Dependency: [D5/S3/Analysis/IntervalStreams/LevelwiseOverlap](LevelwiseOverlap.md)
