# Level shifts for sequences of rational intervals

## Abstract

Sharp level shifts keep sums, products and inverses at interval widths up to 2^-k.

An interval has two endpoints, which are exact finite ratios and are compared by value. A sequence I assigns to each natural number k, its level, an interval I(k) with endpoints lower(I, k) and upper(I, k). It is ordered when each lower endpoint is at most the upper one, and nested when every later interval lies inside every earlier one. The width of an interval is its upper minus its lower endpoint. The condition rate(I) says that the width of I(k) has absolute value at most 2^-k at every level k, and dyadic(I) says that I is ordered and nested and satisfies rate(I).

The sequence sample(f, I) has level f(k) of I as its level k, and later(t, I) has level k + t of I as its level k. Sums, products, reflections and inverses of sequences are formed level by level with interval arithmetic, and the inverse uses 1/0 = 0. The magnitude mag(I, k) is the larger absolute value of the two endpoints at level k. Two sequences overlap when at every level each lower endpoint is at most the other upper endpoint.

All other letters stand for natural numbers, except that c and e are ratios. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Sampling reaches the dyadic rate).**

$${(\forall I, f, \left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{nested}\left(I\right)\right) \land {(\forall k, \left|\operatorname{width}\left(I, \operatorname{f}\left(k\right)\right)\right| \le 2^{-k})}\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{sample}\left(\operatorname{runningMax}\left(f\right), I\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.sampling_reaches_dyadic_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here width(I, j) is the width of I(j), and runningMax(f) sends k to the maximum of f(0), …, f(k). The chosen levels f(k) may come in any order.

This is Omega.RatioInterval.Sequence.isDyadic_sample_runningMax.

**Theorem 1.2 (Sampling keeps the overlap).**

$${(\forall I, J, f, g, \left(\left(\operatorname{nested}\left(I\right) \land \operatorname{nested}\left(J\right)\right) \land \operatorname{overlap}\left(I, J\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{sample}\left(f, I\right), \operatorname{sample}\left(g, J\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.overlap_after_sampling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two sequences may be read at different levels, in any order. In particular the level shifts of the theorems below keep overlapping sequences overlapping.

This is Omega.RatioInterval.Sequence.overlap_sample.

**Theorem 1.3 (The moduli of all sequences with the dyadic rate).**

$${(\forall mu, {(\forall I, \operatorname{rate}\left(I\right) \Rightarrow \operatorname{modulus}\left(mu, I\right))} \Leftrightarrow {(\forall e, 0 < e \Rightarrow 2^{-\operatorname{mu}\left(e\right)} \le e)})} \land {(\forall I, \operatorname{rate}\left(I\right) \Rightarrow \operatorname{modulus}\left(denPred, I\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.dyadic_rate_moduli` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The condition modulus(μ, I) says that for every ratio e > 0 and every level k ≥ μ(e) the width of I(k) has absolute value at most e, and mu is written for μ. The function denPred sends a ratio to the predecessor of its denominator.

These are Omega.RatioInterval.Sequence.modulus_of_dyadicRate_iff and modulus_of_dyadicRate.

**Theorem 1.4 (A sum needs one more level, and one is enough).**

$$\left(\left(\left({(\forall c, \operatorname{dyadic}\left(\operatorname{const}\left(c\right)\right))} \land {(\forall I, \operatorname{dyadic}\left(I\right) \Rightarrow \operatorname{dyadic}\left(-I\right))}\right) \land {(\forall I, J, \left(\operatorname{dyadic}\left(I\right) \land \operatorname{dyadic}\left(J\right)\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{later}\left(1, I\right) + \operatorname{later}\left(1, J\right)\right))}\right) \land \operatorname{dyadic}\left(S\right)\right) \land {(\forall k, m, n, m \le k \Rightarrow \left(2^{-k} < \operatorname{width}\left(\operatorname{S}\left(m\right) + \operatorname{S}\left(n\right)\right) \land 2^{-k} < \operatorname{width}\left(\operatorname{S}\left(n\right) + \operatorname{S}\left(m\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.sum_level_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sequence const(c) has the interval [c, c] at every level, and S is the sequence with S(k) = [0, 2^-k]. The last clause shows that no level m ≤ k of one summand will do for level k of the sum, whatever level n of the other summand is used.

These are Omega.RatioInterval.Sequence.isDyadic_const, isDyadic_neg, isDyadic_add, isDyadic_shrinking and add_shrinking_early_too_wide.

**Theorem 1.5 (The level shifts of a product).**

$${(\forall I, J, \left(\operatorname{dyadic}\left(I\right) \land \operatorname{dyadic}\left(J\right)\right) \Rightarrow \left({(\forall s, t, \left(\operatorname{mag}\left(I, t + 1\right) \le 2^{s} \land \operatorname{mag}\left(J, s + 1\right) \le 2^{t}\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{later}\left(t + 1, I\right) \cdot \operatorname{later}\left(s + 1, J\right)\right))} \land \operatorname{dyadic}\left(\operatorname{later}\left(\operatorname{e}\left(J\right) + 1, I\right) \cdot \operatorname{later}\left(\operatorname{e}\left(I\right) + 1, J\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.product_level_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number e(I) is the absolute value of the numerator of mag(I, 0), so that every magnitude of I is at most 2^e(I). Each factor is shifted by the exponent of the other one plus one.

These are Omega.RatioInterval.Sequence.isDyadic_mul and isDyadic_mul_magnitudeLevel.

**Theorem 1.6 (The level shifts of a product cannot be smaller).**

$${(\forall s, t, \left(\operatorname{dyadic}\left(\operatorname{B}\left(s\right)\right) \land {(\forall k, \operatorname{mag}\left(\operatorname{B}\left(s\right), k\right) \le 2^{s})}\right) \land {(\forall k, m, n, 0 < k + s + t \Rightarrow \left(\left(m \le k + t \Rightarrow 2^{-k} < \operatorname{width}\left(\operatorname{B}\left(s, m\right) \cdot \operatorname{B}\left(t, n\right)\right)\right) \land \left(m \le k + s \Rightarrow 2^{-k} < \operatorname{width}\left(\operatorname{B}\left(s, n\right) \cdot \operatorname{B}\left(t, m\right)\right)\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.product_shift_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sequence B(s) has the interval B(s, j) = [2^s - 2^-j, 2^s] at level j. The condition excludes only the case k = s = t = 0. By the previous theorem level k + t + 1 of the first factor and level k + s + 1 of the second are enough, so for these sequences the shifts are the smallest possible.

These are Omega.RatioInterval.Sequence.isDyadic_below, magnitude_below_le and mul_below_early_too_wide.

**Theorem 1.7 (The level shift of an inverse).**

$${(\forall I, N, \operatorname{dyadic}\left(I\right) \Rightarrow \left({(\forall t, {(2^{-t} \le \operatorname{lower}\left(I, N\right) \lor \operatorname{upper}\left(I, N\right) \le -2^{-t})} \Rightarrow \left(\operatorname{avoidsZero}\left(\operatorname{inverse}\left(\operatorname{sample}\left(\operatorname{level}\left(N, t\right), I\right)\right)\right) \land \operatorname{dyadic}\left(\operatorname{inverse}\left(\operatorname{sample}\left(\operatorname{level}\left(N, t\right), I\right)\right)\right)\right))} \land \left(\operatorname{avoidsZeroAt}\left(I, N\right) \Rightarrow \left(\operatorname{avoidsZero}\left(\operatorname{inverse}\left(\operatorname{sample}\left(\operatorname{level}\left(N, \operatorname{gap}\left(I, N\right)\right), I\right)\right)\right) \land \operatorname{dyadic}\left(\operatorname{inverse}\left(\operatorname{sample}\left(\operatorname{level}\left(N, \operatorname{gap}\left(I, N\right)\right), I\right)\right)\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.inverse_level_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The function level(N, t) sends k to max(N, k + 2t). The condition avoidsZeroAt(I, N) says that both endpoints of I(N) are positive or both are negative, and avoidsZero requires this at every level. The number gap(I, N) is the larger of the predecessors of the two denominators of I(N).

These are Omega.RatioInterval.Sequence.isDyadic_inv and isDyadic_inv_gapLevel.

**Theorem 1.8 (The level shift of an inverse cannot be smaller).**

$${(\forall t, \operatorname{dyadic}\left(\operatorname{A}\left(t\right)\right) \land {(\forall k, m, \left(2 \le k + t \land m < \operatorname{level}\left(0, t, k\right)\right) \Rightarrow 2^{-k} < \operatorname{width}\left(\operatorname{inverse}\left(\operatorname{A}\left(t, m\right)\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.inverse_shift_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sequence A(t) has the interval A(t, j) = [2^-t, 2^-t + 2^-j] at level j, and level(0, t, k) = k + 2t. All intervals of A(t) lie at distance 2^-t from zero, so the previous theorem applies with N = 0 and gives the level k + 2t.

These are Omega.RatioInterval.Sequence.isDyadic_above and inv_above_too_wide.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.dyadic_rate_moduli`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.inverse_level_shift`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.inverse_shift_sharp`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.overlap_after_sampling`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.product_level_shift`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.product_shift_sharp`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.sampling_reaches_dyadic_rate`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/DyadicLevelShifts.sum_level_shift`
