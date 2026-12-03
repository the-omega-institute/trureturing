# Physical periods in the literal increment–halt game

## Abstract

Exact periods and a word-gain checker for the literal increment-halt game.

Meyerovitch and Young's Question 6.1 asks about computing the offline game value and its membership in ℚ(√2), as stated in arXiv:2603.21449v1. For each legal Alice walk, Bob minimizes the paired cost over three-state walks with both Bob endpoints free. The least terminal score from the all-zero input is the physical payoff. The four periods below are the witnesses from Section 18 of theory PR 63. https://arxiv.org/html/2603.21449v1#S6.Thmlemma1 https://github.com/the-omega-institute/trureturing-source-theories/pull/63

**Definition 1.1 (Four literal edge words close at P).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWalk`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWalk` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The 2-edge word takes the constant −1 connector P → Cleanup and closes with branch 0. The 9-edge word takes prelude, afterX, seed, startMachine, incEntry, incFirstExit, incSecondExit, halt and close, with respective zero-based branch indices (4, 4, 1, 5, 5, 1, 5, 5, 0).

The 14-edge word inserts the cleanup loop branches (1, 5, 1, 5, 5) immediately before close. The 19-edge word inserts two copies of that list. Each word is a walk from P back to P in the original compiler graph.

**Theorem 1.2 (Lengths count individual Alice edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWord_length`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWord_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The edge lists have lengths 2, 9, 14 and 19, counting each connector, cleanup loop and closing branch as one edge.

**Theorem 1.3 (Each period has one rewarded closing edge).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWord_marks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWord_marks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The mark is the final Cleanup → P edge. Adding reward e to every matrix entry on marked edges adds e once per period.

**Theorem 1.4 (Quadratic arithmetic realizes the real score update).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.run_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.run_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The replay uses exact a + b√2 with integer coefficients, with matrix rows as Bob sources and columns as destinations. It commutes with the real min-plus recurrence at every nonnegative common scale. The matrix entries in the replay are three times the physical entries.

**Theorem 1.5 (Each period returns a scalar score from zero).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.period_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.period_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put d = (10√2 − 14)/3. In order of lengths 2, 9, 14 and 19, the unrewarded physical terminal triples from zero have common entries −5/3, −d, −d/2 and 0. The exact replay checks the three Bob coordinates.

**Theorem 1.6 (A rewarded period acts by scalar translation).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.period_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.period_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any scalar incoming triple and real reward e, the period adds its unrewarded physical gain plus e to every coordinate. Copies concatenate at P with scalar scores at every completed copy.

**Theorem 1.7 (Repeating the legal words realizes the four rates).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.repeat_payoff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.repeat_payoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n copies of a period of length L and unrewarded gain g, the free-endpoint payoff is exactly n(e + g) at horizon nL. The rates per physical edge for lengths 2, 9, 14 and 19 are (e − 5/3)/2, (e − d)/9, (e − d/2)/14 and e/19, respectively.

**Theorem 1.8 (Two exact traces certify a bound on mean gain).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.checkWordGain_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.checkWordGain_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The checker checkWordGain replays each edge from (−6, −6, 0) and (0, 6, 0) in triple-score units over ℤ[√2], checking each supplied score. For terminal triples L and U at those inputs, it tests the gain at −6, 0, 6 and the three column kinks Uⱼ − Lⱼ − 6.

If the check accepts a quadratic bound, its real value bounds nine times the unrewarded physical mean gain of the word for all inputs (min(v+y,v), v+y, v) with real v and y in [−2,2].

**Theorem 1.9 (The two-edge shortcut checks a sharp gain bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.shortcut_gain_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.shortcut_gain_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shortcut proof uses checkWordGain_sound with a certificate verified by decide +kernel. Its bound is −15 in the checker's units, so the physical mean gain is at most −5/3 throughout the marked-boundary interval. Scalar input attains that bound.

## Subsequent claims in theory PR 63

Section 18 gives the exact minimum unrewarded mean losses for connector-free inter-mark pieces of lengths 9–18. It then proves the matching upper bound over all legal words. The value is zero for e ≤ 0 and equals max{e/19, (e − d)/9, (e − 5/3)/2} for e ≥ 0. https://github.com/the-omega-institute/trureturing-source-theories/pull/63

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.checkWordGain_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWalk`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWord_length`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.periodWord_marks`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.period_shift`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.period_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.repeat_payoff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.run_spec`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods.shortcut_gain_bound`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope](Q61EndpointEnvelope.md)
