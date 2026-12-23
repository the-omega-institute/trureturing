# The real number of a rational interval stream

## Abstract

Overlap is transitive through a nested rational stream iff it determines one real.

The streams here have rational endpoints. As in the module on levelwise overlap, nested means that later intervals lie inside earlier ones, ordered means that each lower endpoint is at most the upper endpoint of the same interval, and overlap(I, J) means that the intervals of I and J meet at every level. For a real number r, liesIn(r, J) says that r belongs to every interval of J.

**Theorem 1.1 (Overlap means a common real number).**

$${\forall I, J, \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \land \left(\operatorname{nested}\left(J\right) \land \operatorname{ordered}\left(J\right)\right)\right) \Rightarrow \left(\operatorname{overlap}\left(I, J\right) \Leftrightarrow {\exists r, \operatorname{liesIn}\left(r, I\right) \land \operatorname{liesIn}\left(r, J\right)}\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/CommonReal.overlap_iff_common_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each level take the larger of the two lower endpoints and the smaller of the two upper endpoints. These are the intersections of the two intervals; they are nonempty by overlap and nested, so the supremum of their lower endpoints lies in all of them by completeness. A common real number conversely lies in both intervals at each level. The widths play no role: each stream closes in on a point or on a real interval, and overlap records that these two limits meet. When both streams determine a single real number, overlap is equality of those numbers.

**Theorem 1.2 (Vanishing width, one real number, transitivity).**

$${\forall J, \left(\operatorname{nested}\left(J\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow \left({{\forall e, 0 < e \Rightarrow {\exists m, \operatorname{upper}\left(J, m\right) - \operatorname{lower}\left(J, m\right) < e}} \Leftrightarrow {\exists! r, \operatorname{liesIn}\left(r, J\right)}} \land {{\exists! r, \operatorname{liesIn}\left(r, J\right)} \Leftrightarrow {\forall I, K, \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \land \left(\operatorname{nested}\left(K\right) \land \operatorname{ordered}\left(K\right)\right)\right) \Rightarrow \left(\left(\operatorname{overlap}\left(I, J\right) \land \operatorname{overlap}\left(J, K\right)\right) \Rightarrow \operatorname{overlap}\left(I, K\right)\right)}}\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/CommonReal.shrinking_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the width vanishes, J traps no pair of rationals x < y: far enough down its intervals are narrower than y − x. The criterion for middle streams then gives transitivity. If two different real numbers lay in all intervals of J, two rationals strictly between them would be trapped, so transitivity leaves only one real number. Finally suppose the width is always at least some e > 0 and let L be the supremum of the lower endpoints. By nesting every upper endpoint is at least L + e, so L and L + e both lie in all intervals.

Nesting of J is needed for this equivalence. The stream that alternates between [0, 1] and [2, 3] keeps width one and has no real number in common to all its intervals, yet it traps no pair x < y, so overlap is transitive through it. The constant stream [0, 1] satisfies none of the three conditions.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/CommonReal.overlap_iff_common_real`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/CommonReal.shrinking_tfae`
- Dependency: [D5/S3/Analysis/IntervalStreams/LevelwiseOverlap](LevelwiseOverlap.md)
