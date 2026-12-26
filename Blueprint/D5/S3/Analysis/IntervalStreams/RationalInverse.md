# Inverses of rational interval streams

## Abstract

Away from zero, inverting a ratio-interval stream keeps and reflects its structure.

Endpoints are exact finite ratios, compared by value. The inverse of an interval stream I has lower endpoint 1/upper(I, n) and upper endpoint 1/lower(I, n), with 1/0 = 0. The stream avoids zero, written avoidsZero(I), when at every level both endpoints are positive or both are negative. The other notions are those of the modules on levelwise overlap and on the arithmetic of rational interval streams.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on inverses of interval streams states the same laws for linear ordered fields.

**Theorem 1.1 (Laws of the inverse).**

$$\left({(\forall I, \left(\operatorname{ordered}\left(I\right) \Rightarrow \left(\operatorname{ordered}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow {(\forall n, {({(0 < \operatorname{lower}\left(I, n\right) \land 0 < \operatorname{upper}\left(I, n\right))} \lor {(\operatorname{lower}\left(I, n\right) < 0 \land \operatorname{upper}\left(I, n\right) < 0)})} \lor {(\operatorname{lower}\left(I, n\right) = 0 \land \operatorname{upper}\left(I, n\right) = 0)})}\right)\right) \land \left(\operatorname{overlap}\left(I \cdot \operatorname{inverse}\left(I\right), \operatorname{const}\left(1\right)\right) \Leftrightarrow {(\forall n, \neg {(\operatorname{lower}\left(I, n\right) = 0 \land \operatorname{upper}\left(I, n\right) = 0)})}\right))} \land {(\forall I, J, \left(\operatorname{avoidsZero}\left(I\right) \land \operatorname{avoidsZero}\left(J\right)\right) \Rightarrow \left(\operatorname{overlap}\left(\operatorname{inverse}\left(I\right), \operatorname{inverse}\left(J\right)\right) \Leftrightarrow \operatorname{overlap}\left(I, J\right)\right))}\right) \land {(\forall I, \operatorname{avoidsZero}\left(I\right) \Rightarrow \left(\left(\left(\operatorname{ordered}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow \operatorname{ordered}\left(I\right)\right) \land \left(\operatorname{nested}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow \operatorname{nested}\left(I\right)\right)\right) \land \left(\operatorname{keeps}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow \operatorname{keeps}\left(I\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalInverse.inverse_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause concerns ordered streams. The other clauses assume no order of endpoints.

At each level this theorem applies Omega.RatioInterval.ordered_inv_iff_of_ordered, overlap_mul_inv_one_iff, overlap_inv_iff, ordered_inv_iff and inside_inv_iff. The clause on kept bounds is Omega.RatioInterval.Sequence.keeps_inv_iff.

**Theorem 1.2 (An explicit modulus of the inverse).**

$${(\forall I, mu, d, N, \left(\left(\operatorname{modulus}\left(mu, I\right) \land 0 < d\right) \land {(\forall n, N \le n \Rightarrow \left(d \le \left|\operatorname{lower}\left(I, n\right)\right| \land d \le \left|\operatorname{upper}\left(I, n\right)\right|\right))}\right) \Rightarrow {(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(N, \operatorname{mu}\left(d \cdot d \cdot e\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(\operatorname{inverse}\left(I\right), n\right) \le e)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RationalInverse.inverse_modulus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

As in the arithmetic of streams, modulus(μ, I) says that for every ratio e > 0 and every level n ≥ μ(e) the absolute width of I is at most e, and mu is written for μ. The endpoints may have different signs.

This is the direct application of Omega.RatioInterval.Sequence.modulus_inv to the levels of I.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalInverse.inverse_laws`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RationalInverse.inverse_modulus`
- Dependency: [D5/S3/Analysis/IntervalStreams/RationalArithmetic](RationalArithmetic.md)
