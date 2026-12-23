# Levelwise overlap of interval streams

## Abstract

Levelwise overlap of interval streams is transitive through exactly those middle streams that trap no gap.

An interval stream I is a sequence of lower endpoints lower(I, n) and upper endpoints upper(I, n) in a type with a transitive total relation ≤; antisymmetry is not needed, so fractions that represent the same number may stay distinct. The relation overlap(I, J) says that lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) at every level n. When the endpoints of each interval are in order, written ordered(I), this says that the two closed intervals meet at every level. The stream is nested when lower endpoints never decrease and upper endpoints never increase.

Overlap at one level is not transitive: two intervals can touch opposite ends of a third. What repairs transitivity is information from deeper levels. A stream settles when for each n there is a later level from which on every lower endpoint is at least lower(I, n) and every upper endpoint is at most upper(I, n); nested streams settle, with n itself as that level. A pair (x, y) is trapped by J, written traps(J, x, y), when from some level on every interval of J has lower endpoint at most x and upper endpoint at least y.

**Theorem 1.1 (Transitivity through a middle stream).**

$${{\forall x, y, \operatorname{traps}\left(J, x, y\right) \Rightarrow y \le x} \Leftrightarrow {\forall I, K, \left(\operatorname{settles}\left(I\right) \land \operatorname{settles}\left(K\right)\right) \Rightarrow \left(\left(\operatorname{overlap}\left(I, J\right) \land \operatorname{overlap}\left(J, K\right)\right) \Rightarrow \operatorname{overlap}\left(I, K\right)\right)}} \land {{\forall x, y, \operatorname{traps}\left(J, x, y\right) \Rightarrow y \le x} \Leftrightarrow {\forall I, K, \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \land \left(\operatorname{nested}\left(K\right) \land \operatorname{ordered}\left(K\right)\right)\right) \Rightarrow \left(\left(\operatorname{overlap}\left(I, J\right) \land \operatorname{overlap}\left(J, K\right)\right) \Rightarrow \operatorname{overlap}\left(I, K\right)\right)}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/LevelwiseOverlap.transitive_middle_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The stream J is arbitrary. The three conditions are therefore equivalent: J traps no pair with x strictly below y; overlap is transitive through J between all settling streams; overlap is transitive through J between all nested streams with ordered endpoints.

If I and K overlap J but the lower endpoint of I at level n were not at most the upper endpoint of K there, those two endpoints would form a pair trapped by J, because both streams settle; the other inequality is symmetric. Conversely, let J trap a pair with x ≤ y from level n on. Finitely many endpoints have a common bound in a total preorder, so there is one interval around x that meets the first n intervals of J; repeating it n times and then taking [x, x] forever gives a nested stream overlapping J. The same construction around y gives a second one. Transitivity at level n then forces y ≤ x.

The constant streams [0, 0], [0, 1] and [1, 1] show the simplest failure: the middle one traps the pair (0, 1). The condition is weaker than small width for a middle stream that is not nested: the intervals [n, n + 1] all have width one and trap no pair with x < y.

**Theorem 1.2 (The outer streams must settle).**

$${\forall x, y, \left(\neg y \le x\right) \Rightarrow {\exists I, J, K, \left(\left(\operatorname{ordered}\left(I\right) \land \left(\left(\operatorname{nested}\left(J\right) \land \operatorname{ordered}\left(J\right)\right) \land {\forall s, t, \operatorname{traps}\left(J, s, t\right) \Rightarrow t \le s}\right)\right) \land \left(\operatorname{nested}\left(K\right) \land \operatorname{ordered}\left(K\right)\right)\right) \land \left(\left(\operatorname{overlap}\left(I, J\right) \land \operatorname{overlap}\left(J, K\right)\right) \land \left(\neg \operatorname{overlap}\left(I, K\right)\right)\right)}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/LevelwiseOverlap.settling_hypothesis_necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take I equal to [x, x] at level zero and [y, y] afterwards, J equal to [x, y] at level zero and [y, y] afterwards, and K constantly [y, y]. Then J and K are nested, J has shrunk to a point after one step, and only I breaks nesting; I and K are disjoint at level zero. Overlap is symmetric, so the hypothesis on K is needed in the same way.

**Theorem 1.3 (Overlap of exact rational streams).**

$$\left({\forall I, \operatorname{ordered}\left(I\right) \Rightarrow \operatorname{overlap}\left(I, I\right)} \land {\forall I, J, \operatorname{overlap}\left(I, J\right) \Rightarrow \operatorname{overlap}\left(J, I\right)}\right) \land {\forall I, J, K, \left(\left(\operatorname{settles}\left(I\right) \land \operatorname{settles}\left(K\right)\right) \land {\forall e, 0 < e \Rightarrow {\forall n, {\exists m, n \le m \land \operatorname{upper}\left(J, m\right) - \operatorname{lower}\left(J, m\right) < e}}}\right) \Rightarrow \left(\left(\operatorname{overlap}\left(I, J\right) \land \operatorname{overlap}\left(J, K\right)\right) \Rightarrow \operatorname{overlap}\left(I, K\right)\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/LevelwiseOverlap.rational_overlap_equivalence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Endpoints are exact ratios: an integer numerator over a positive denominator, compared by cross multiplication. The width condition asks that for every positive ratio e and every level n some level m ≥ n has width below e. No rate is prescribed and J need not be nested. In particular overlap is an equivalence relation on the nested streams with ordered endpoints whose width tends to zero, and a bound such as two to the power minus n is one way to guarantee the width condition.

If J trapped a pair with x < y, then at every deep level the gap y − x would be at most the width of J, since y is at most the upper endpoint and x at least the lower one. This contradicts a width below y − x. The comparison of differences is carried out on cross products of integers.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/LevelwiseOverlap.rational_overlap_equivalence`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/LevelwiseOverlap.settling_hypothesis_necessary`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/LevelwiseOverlap.transitive_middle_iff`
