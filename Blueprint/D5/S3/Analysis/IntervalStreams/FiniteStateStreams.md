# Interval sequences of finite machines

## Abstract

Machines with n states give the nested interval streams that settle from level n-1.

An interval has two endpoints, which are exact finite ratios and are compared by value. A sequence I assigns to each natural number k, its level, an interval I(k) with endpoints lower(I, k) and upper(I, k). It is ordered when each lower endpoint is at most the upper one, and nested when every later interval lies inside every earlier one. The width of an interval is its upper minus its lower endpoint. It is dyadic when it is ordered and nested and the width of I(k) is at most 2^-k at every level k.

The condition generated(I, n) says that there are a type covered by a list of at most n states, a step function on it, a starting state and an output interval for each state such that I(k) equals the output after k steps. Equality of intervals means that both pairs of endpoints agree as ratios; it is written same(I, J). The condition settled(I, n) says that from level n on all intervals of I lie inside each other. The condition shrinks(I) says that the widths tend to zero: for every ratio e > 0 there is a level from which on every width has absolute value at most e.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The number of states is the settling level plus one).**

$${(\forall I, n, \operatorname{nested}\left(I\right) \Rightarrow \left(\operatorname{generated}\left(I, n + 1\right) \Leftrightarrow \operatorname{settled}\left(I, n\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.generated_iff_settled` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The endpoints need not be in order, and the widths need not tend to zero.

This is Omega.IntervalMachine.generatedBy_iff.

**Theorem 1.2 (The number of states cannot be smaller).**

$${(\forall n, \left(\operatorname{dyadic}\left(\operatorname{T}\left(n\right)\right) \land \operatorname{generated}\left(\operatorname{T}\left(n\right), n + 2\right)\right) \land \left(\neg {(\operatorname{generated}\left(\operatorname{T}\left(n\right), n + 1\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.state_count_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sequence T(n) has the interval [0, 2^-k] at each level k ≤ n and the interval [0, 0] at each level k > n.

This is Omega.IntervalMachine.shrinkThenStop_sharp.

**Theorem 1.3 (Finite machines give exactly the rational limits).**

$${(\forall I, \operatorname{nested}\left(I\right) \Rightarrow {(\forall n, \left(\operatorname{generated}\left(I, n + 1\right) \land \operatorname{shrinks}\left(I\right)\right) \Leftrightarrow {(\exists r, {(\forall k, n \le k \Rightarrow \operatorname{same}\left(\operatorname{I}\left(k\right), \operatorname{point}\left(r\right)\right))})})})} \land {(\forall r, \operatorname{dyadic}\left(\operatorname{const}\left(r\right)\right) \land \operatorname{generated}\left(\operatorname{const}\left(r\right), 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.finite_states_iff_rational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here r is a ratio, point(r) is the interval [r, r], and const(r) is the sequence with this interval at every level.

These are Omega.IntervalMachine.generatedBy_and_shrinks_iff and one_state, and Omega.RatioInterval.Sequence.isDyadic_const.

**Theorem 1.4 (The limit of a finite machine).**

$${(\forall I, n, \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{rate}\left(I\right)\right) \land \operatorname{generated}\left(I, n + 1\right)\right) \Rightarrow {(\exists r, \left({(\forall k, n \le k \Rightarrow \operatorname{same}\left(\operatorname{I}\left(k\right), \operatorname{point}\left(r\right)\right))} \land {(\forall k, \operatorname{lower}\left(I, k\right) \le r \land r \le \operatorname{upper}\left(I, k\right))}\right) \land {(\forall x, {(\forall k, \operatorname{lower}\left(I, k\right) \le x \land x \le \operatorname{upper}\left(I, k\right))} \Rightarrow x = r)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.finite_state_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The condition rate(I) says that the width of I(k) has absolute value at most 2^-k at every level k. The equation between x and r is equality of ratios.

This is Omega.IntervalMachine.rational_limit.

**Theorem 1.5 (Settling means finitely many intervals).**

$${(\forall I, \operatorname{nested}\left(I\right) \Rightarrow \left({(\exists values, {(\forall k, {(\exists J, \operatorname{mem}\left(J, values\right) \land \operatorname{same}\left(\operatorname{I}\left(k\right), J\right))})} \land {(\forall J, \operatorname{mem}\left(J, values\right) \Rightarrow {(\exists k, \operatorname{same}\left(\operatorname{I}\left(k\right), J\right))})})} \Leftrightarrow {(\exists n, \operatorname{settled}\left(I, n\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.settles_iff_finitely_many_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here values is a finite list of intervals. The list must contain an equal of every interval of the sequence, and each of its entries must equal an interval of the sequence.

This is Omega.IntervalMachine.settled_iff_exactValues.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.finite_state_limit`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.finite_states_iff_rational`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.generated_iff_settled`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.settles_iff_finitely_many_values`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/FiniteStateStreams.state_count_sharp`
