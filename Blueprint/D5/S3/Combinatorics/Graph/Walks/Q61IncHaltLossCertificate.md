# Loss certificates for short guarded increment–halt returns

## Abstract

Independent exact checker and attaining words for guarded increment-halt returns.

In the increment–halt instance for Meyerovitch and Young's Question 6.1, a guarded return starts at P, follows compiler branches through Cleanup, and ends with one closing mark. Each edge counts toward the duration, including the mark. The initial Bob score is (min(v+y,v), v+y, v) with v real and y in [−2,2]. Gain throughout this module means nine times the change in the unrewarded physical mean score. https://arxiv.org/html/2603.21449v1#S6.Thmlemma1 https://github.com/the-omega-institute/trureturing-source-theories/pull/63

**Definition 1.1 (Two triples bound the gain over the input interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.rawMaximum`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.rawMaximum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a pair of triples A and B, the envelope in column j is min(Y + 6 + Aⱼ, Bⱼ), with Y = 3y. The checker first evaluates this envelope at −6 and 6 to get normalized readouts L and U. These readouts reconstruct the same envelope on the entire interval, even for arbitrary supplied triples.

Subtracting the input sum (Y + min(Y,0)) from the sum of the three envelope coordinates gives a piecewise affine gain. The checker takes its exact maximum over −6, 0, 6 and the three kinks Uⱼ − Lⱼ − 6 using ℤ[√2] arithmetic.

**Definition 1.2 (The current phase gives a lower bound on final length).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.remaining`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.remaining` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lower bounds on edges still needed, including the closing mark, are 9, 8, 7, 6, 5, 4, 3, 2 and 1 for P, X, Y, Seed, Q0, Left, Right, Halt and Cleanup, respectively. After n edges at phase p, every completion has total length at least n + remaining(p). That bound never decreases along an unmarked guarded edge. Every guarded return has length at least 9.

Each unrewarded edge has nonpositive diagonal sum, so appending an edge cannot increase the raw mean. The gain targets are nondecreasing with length. A prefix whose gain is strictly below the target for n + remaining(p) stays below the target at any eligible final length.

**Definition 1.3 (The checker recomputes every successor).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.checkLayer`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.checkLayer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every supplied pair in each phase bucket at elapsed length n, the checker enumerates all guarded compiler branches from that phase and advances both triples by the exact min-plus update. It checks every closing branch against the target at length n + 1.

An unmarked successor with earliest possible finish after 18 can be discarded. Otherwise, an absent hint requires a strict gain cutoff at its earliest possible finish. An index hint must resolve in the destination phase bucket at layer n + 1, and the indexed pair must dominate the successor in all six coordinates. Each comparison is recomputed from the supplied data.

**Theorem 1.4 (Accepted layers cover every eligible guarded prefix).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.frontier_invariant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.frontier_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any accepted frontiers and hints, every actual prefix with n + remaining(p) at most 18 is strictly below its cutoff on the full physical input interval, or has its two exact endpoint triples dominated by a pair in its own phase and length bucket. The proof starts from the exact empty-word pair at P. Min-plus monotonicity preserves the dominance under each legal step.

**Theorem 1.5 (Accepted layers bound each guarded short return).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.shortReturn_gain_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.shortReturn_gain_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A graph walk from P to Cleanup consisting of unmarked guarded edges, followed by any compiler closing branch, is a ShortReturn. If the layers are accepted, every such return of length n at most 18 has gain at most target(n) for every real v and every y in [−2,2]. The checker treats the closing mark as terminal.

**Theorem 1.6 (A literal word reaches the target at each duration).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.target_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.target_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each operation is followed by its zero-based compiler branch index in brackets. The kernel checks word length, legality, the input interval, every score checkpoint and equality to the target. The common offset v is zero in these traces.

9 edges, y = 0. prelude[4], afterX[4], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], close[0].

10 edges, y = 2 − √2. advanceX[1], prelude[4], afterX[10], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], close[0].

11 edges, y = 0. advanceX[1], prelude[4], clearX[4], afterX[4], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], close[0].

12 edges, y = 0. prelude[4], afterX[4], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], cleanup[1], cleanup[5], cleanup[1], close[2].

13 edges, y = 2 − √2. advanceX[1], prelude[4], afterX[10], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], cleanup[1], cleanup[5], cleanup[1], close[2].

14 edges, y = 0. prelude[4], afterX[4], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], cleanup[1], cleanup[5], cleanup[1], cleanup[5], cleanup[5], close[0].

15 edges, y = 2 − √2. advanceX[1], prelude[4], afterX[10], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], cleanup[1], cleanup[5], cleanup[1], cleanup[5], cleanup[5], close[0].

16 edges, y = 0. advanceX[1], prelude[4], clearX[4], afterX[4], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], cleanup[1], cleanup[5], cleanup[1], cleanup[5], cleanup[5], close[0].

17 edges, y = 5 − 3√2. advanceX[4], advanceX[1], advanceX[1], prelude[4], afterX[10], seed[1], startMachine[5], incEntry[5], incFirstExit[1], incSecondExit[5], halt[5], cleanup[1], cleanup[5], cleanup[1], cleanup[5], cleanup[5], close[0].

18 edges, y = 0. prelude[4], afterX[4], seed[1], seedLoop[1], startMachine[5], incEntry[5], incBulk[2], incBulk[0], incBulk[2], incBulk[0], incBulk[2], incBulk[2], incFirstExit[1], incTransfer[1], incTransfer[1], incSecondExit[5], halt[5], close[2].

In gain units the attained targets are 42 − 30√2 for lengths 9–11, −30 + 21√2 for 12–13, 21 − 15√2 for 14–17, and 195 − 138√2 for 18.

**Definition 1.7 (The concrete upper certificate remains a hypothesis).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.FiniteUpperCheck`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.FiniteUpperCheck` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

FiniteUpperCheck asks for frontiers and hints whose layer zero equals the prescribed start frontier and whose checks all return true for elapsed layers 0 through 17. The start frontier has the two endpoint triples (−6,−6,0) and (0,6,0) as one pair at P and empty buckets at the other phases. Existence of data passing all eighteen checks remains to be proved.

**Theorem 1.8 (The finite upper check suffices for exact maxima).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.shortReturn_table`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.shortReturn_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given FiniteUpperCheck, the target at each length from 9 through 18 is an upper bound for all guarded returns and all allowed inputs. At each length the attaining word and input difference work for every common offset v. The corresponding minimum unrewarded physical mean loss is the negative of the target divided by nine, under the same hypothesis.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.FiniteUpperCheck`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.checkLayer`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.frontier_invariant`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.rawMaximum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.remaining`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.shortReturn_gain_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.shortReturn_table`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate.target_attained`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods](Q61IncHaltPeriods.md)
