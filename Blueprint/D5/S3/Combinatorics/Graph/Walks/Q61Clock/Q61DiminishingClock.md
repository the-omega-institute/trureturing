# The three-state diminishing clock

## Abstract

Three-state min-plus clock with an exact mark reset and a positive reciprocal-length gain bound.

Question 6.1 in Tom Meyerovitch and Aidan Young's Rationality and computability of the covering radius for sofic shifts (arXiv:2603.21449v1) asks whether the offline value V of equation (6) can be computed exactly in finite time for two primitive graphs with payoffs in ℚ(√2), and whether V always lies in ℚ(√2). Alice chooses the whole legal walk before Bob minimizes over walks with both endpoints free. https://arxiv.org/html/2603.21449v1#S4.E6 https://arxiv.org/html/2603.21449v1#S6.Thmlemma1

The clock is one factor of the nine-state game in Theorem 22.1 of the companion theory. The ordinary proof combines the scaled clock with a three-state counter simulation. A quadratic norm gap keeps negative simulation gains negative after adding the scaled clock gain, and a zero-loss segment can earn positive gain. The resulting nine-state games rule out exact computation with decidable zero comparison even under the promise V ∈ ℚ(√2). Field membership for arbitrary inputs remains open. The formal statements below concern the three-state clock factor. https://github.com/the-omega-institute/trureturing-source-theories/pull/68

**Definition 1.1 (Two unmarked matrices and one mark).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.clockMatrix`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.clockMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In state order (+, −, m), with rows as sources and columns as destinations, the unmarked matrix has rows (d, 3, d), (3, −d, −d) and (3, 3, 0). The two parallel Alice choices use d = θ and d = θ − 1, where θ = √2 − 1. The mark has entry aᵢ + sⱼ for a = (3, 3, 0) and s = (0, 1, 1), so its rows are (3, 4, 4), (3, 4, 4) and (0, 1, 1). All nine entries of each matrix are finite.

**Theorem 1.2 (A mark restores the clock profile).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.mark_reset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.mark_reset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From any real endpoint score vector x, the mark outputs (g, g + 1, g + 1), where g = min(x₊ + 3, x₋ + 3, xₘ). Starting at s, the gain of an unmarked word followed by a mark is this scalar at the final reset. It is also the least final endpoint score. A separate preparing mark sends the physical zero vector to s at zero cost. With that preparing mark included, the free-endpoint payoff equals the reset gain.

**Theorem 1.3 (Every word gains at most 1/(n + 1)).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.gain_le_inv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.gain_le_inv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound holds from s for any n unmarked steps followed by one mark, so the total length is n + 1. At prefix j the two diagonal paths give scores at most Tⱼ and 1 − Tⱼ. The cumulative displacement Tⱼ is congruent to jθ modulo ℤ, so min(Tⱼ, 1 − Tⱼ) is at most the distance from jθ to ℤ. The edges into m and its zero loop bound the reset gain by 1 and by each of these distances. For n ≥ 1, Dirichlet approximation gives one distance at most 1/(n + 1).

**Theorem 1.4 (The half-open rotation attains the positive optimum).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.attained_positive_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.attained_positive_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact maximum is the minimum of 1 and the distances from jθ to ℤ for 1 ≤ j ≤ n. Choose θ − 1 precisely when adding θ to the current phase reaches or crosses 1. At step j the scores are the phase {jθ}, its complement and the running minimum at m. The mark reads that minimum. Irrationality makes it strictly positive for every finite n. For n = 0 the empty unmarked word followed by a mark gains 1.

**Theorem 1.5 (Every optimal gain is a quadratic integer).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.optimalGain_quadraticInteger`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.optimalGain_quadraticInteger` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every n there are integers a and b such that the optimal gain is a + b√2. Each orbit distance is the absolute difference between jθ and a nearest integer. Taking the minimum with the initial gain 1 selects one of these quadratic integers.

**Theorem 1.6 (The m score is nonincreasing on unmarked words).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.suffix_m_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.suffix_m_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero-cost loop at m bounds the final m score by its initial value for every real starting score vector and all unmarked words. In particular the m score stays at most 1 from s and at most 0 from zero. From zero the free-endpoint payoff is also nonpositive both for an unmarked word and for an unmarked word followed by its first mark.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.attained_positive_gain`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.clockMatrix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.gain_le_inv`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.mark_reset`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.optimalGain_quadraticInteger`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock.suffix_m_le`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/MeyerovitchYoungQ61AssignmentGuards](../MeyerovitchYoungQ61AssignmentGuards.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61ClosedCircleTransfer](../Q61ClosedCircleTransfer.md)
