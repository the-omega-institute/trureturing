# Inverses of interval streams

## Abstract

Away from zero, inverting interval streams preserves and reflects their structure.

Endpoints lie in a linear ordered field. The inverse of an interval stream I has lower endpoint 1/upper(I, n) and upper endpoint 1/lower(I, n), with 1/0 = 0. The stream avoids zero, written avoidsZero(I), when at every level both endpoints are positive or both are negative. For ordered streams this says that no interval contains zero. The other notions are those of the modules on levelwise overlap and on the arithmetic of interval streams.

**Theorem 1.1 (Laws of the inverse).**

$$\left({(\forall I, \left(\operatorname{ordered}\left(I\right) \Rightarrow \left(\operatorname{ordered}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow {(\forall n, {({(0 < \operatorname{lower}\left(I, n\right) \land 0 < \operatorname{upper}\left(I, n\right))} \lor {(\operatorname{lower}\left(I, n\right) < 0 \land \operatorname{upper}\left(I, n\right) < 0)})} \lor {(\operatorname{lower}\left(I, n\right) = 0 \land \operatorname{upper}\left(I, n\right) = 0)})}\right)\right) \land \left(\operatorname{overlap}\left(I \cdot \operatorname{inverse}\left(I\right), \operatorname{const}\left(1\right)\right) \Leftrightarrow {(\forall n, \neg {(\operatorname{lower}\left(I, n\right) = 0 \land \operatorname{upper}\left(I, n\right) = 0)})}\right))} \land {(\forall I, J, \left(\operatorname{avoidsZero}\left(I\right) \land \operatorname{avoidsZero}\left(J\right)\right) \Rightarrow \left(\operatorname{overlap}\left(\operatorname{inverse}\left(I\right), \operatorname{inverse}\left(J\right)\right) \Leftrightarrow \operatorname{overlap}\left(I, J\right)\right))}\right) \land {(\forall I, \operatorname{avoidsZero}\left(I\right) \Rightarrow \left(\left(\left(\operatorname{ordered}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow \operatorname{ordered}\left(I\right)\right) \land \left(\operatorname{nested}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow \operatorname{nested}\left(I\right)\right)\right) \land \left(\operatorname{keeps}\left(\operatorname{inverse}\left(I\right)\right) \Leftrightarrow \operatorname{keeps}\left(I\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Inverse.inverse_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A stream that avoids zero only from some level on is covered by dropping the earlier levels. No order of endpoints is assumed in the second and third clause.

If two streams avoid zero and overlap, their intervals lie on the same side of zero at each level, and taking reciprocals reverses the order there. In a nested stream, or in one that keeps its bounds, the side does not change from some level on. Each converse follows by inverting twice. For the clause on I times its inverse, a nonzero endpoint x gives the product x(1/x) = 1.

Avoiding zero cannot be omitted. The constant stream [−1, 1] overlaps itself, but its inverse has lower endpoint 1 and upper endpoint −1 and does not. The stream that is [−1, 1] at level zero and [1, 1] afterwards is nested, while the upper endpoints of its inverse increase from −1 to 1. These examples are not formalized here.

**Theorem 1.2 (An explicit modulus of the inverse).**

$${(\forall I, mu, d, N, \left(\left(\operatorname{modulus}\left(mu, I\right) \land 0 < d\right) \land {(\forall n, N \le n \Rightarrow \left(d \le \left|\operatorname{lower}\left(I, n\right)\right| \land d \le \left|\operatorname{upper}\left(I, n\right)\right|\right))}\right) \Rightarrow {(\forall e, 0 < e \Rightarrow {(\forall n, \operatorname{max}\left(N, \operatorname{mu}\left(d \cdot d \cdot e\right)\right) \le n \Rightarrow \operatorname{absWidth}\left(\operatorname{inverse}\left(I\right), n\right) \le e)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/Inverse.inverse_modulus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

As in the arithmetic of streams, modulus(μ, I) says that for every e > 0 and every level n ≥ μ(e) the absolute width of I is at most e, and mu is written for μ. The width of the inverse is width(I, n)/(lower(I, n) upper(I, n)), and the denominator has absolute value at least d².

Only the size of the endpoints matters. If they have opposite signs, the inverse has its endpoints in the wrong order but its absolute width obeys the same bound. The factor d² is attained by the interval [−d, d], whose inverse has absolute width 2/d.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/Inverse.inverse_laws`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/Inverse.inverse_modulus`
- Dependency: [D5/S3/Analysis/IntervalStreams/Arithmetic](Arithmetic.md)
