# Offline payoffs with a marked return reward

## Abstract

Exact marked-edge rewards and compact block bounds for offline min-plus payoffs.

Meyerovitch and Young's Question 6.1 asks about exact value computation and field membership for primitive offline games over ℚ(√2). The exact payoff shift and the small-reward block bound below support a study of the value's response to rewarding all four guarded C → P return branches in a two-coordinate game. The application uses an ordinary mathematical proof for the projective reset, the exclusion of two marked returns on a tight nonhalting walk, the existence of the value limit, and the differentiability reduction. https://arxiv.org/html/2603.21449v1#S6.Thmlemma1

**Theorem 1.1 (The physical payoff gains one reward per marked occurrence).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.matrixMinimum_reward`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.matrixMinimum_reward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding reward e to every entry of each marked edge matrix shifts all terminal scores by e times the number of marked occurrences, including repetitions. The normalized scores are unchanged. With zero initial scores and both Bob endpoints free, the payoff shifts by that same amount.

**Theorem 1.2 (Blocks with two marks incur uniform positive slack).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_block_slack`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_block_slack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the assignment caps on a finite graph, suppose every legal length-N walk with at least two marked occurrences fails tightness throughout the common projective box. Compactness gives a uniform positive unperturbed slack δ in total-score units. The least slack is attained whenever the loss set is nonempty.

**Theorem 1.3 (Small rewards contribute at most one reward per complete block).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_block_payoff_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_block_payoff_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive N, a common within-row spread bound and the preceding slack hypotheses give a positive reward interval. For a length-T walk from s to t with m Bob states, the free-endpoint payoff is at most T times the base rate plus (H(s) − H(t))/m and e times (⌊T/N⌋ + T mod N).

**Theorem 1.4 (The value limit is at most the base rate plus e/N).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_value_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_value_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the finite-block hypotheses, maximize over legal Alice walks with free endpoints and divide by the horizon. The bounded potential and remainder terms vanish. Any existing limit is at most the base rate plus e/N for sufficiently small nonnegative e. At base rate zero this is the upper bound used in the ordinary nonhalting argument.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_block_payoff_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_block_slack`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.compact_marked_value_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff.matrixMinimum_reward`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61CompactAssignmentSlack](Q61CompactAssignmentSlack.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61TightWalkPayoff](Q61TightWalkPayoff.md)
