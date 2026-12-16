# Finite input and last-empty renewal in the greedy binary queue

## Abstract

Finite input and last-empty renewal in the greedy binary queue.

**Definition 1.1 (One input bit).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.step`

*Formalization.* `D5/S3/Combinatorics/Probability/HePostGreedyQueue.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the input in order, starting from an empty queue. At a nonempty queue, a matching bit deletes the head and a mismatching bit is appended at the tail. At the empty queue the bit becomes the only entry. This is the greedy update in equation (2.1) of He and Post, arXiv 2512.12077v1.

**Theorem 1.2 (The two-run invariant).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.reachable_twoRuns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostGreedyQueue.reachable_twoRuns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every reachable nonempty word has a run of one bit followed by a run of its complement. The latter run can have length zero. Deleting the last head bit makes the complementary run the new queue.

**Theorem 1.3 (Counts for a completed stage).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_stage_exit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_stage_exit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Starting at a monochromatic queue of length l+1, an exit to length k uses l matches and k mismatches before the forced final match. There are binomial(l+k,k) input words of length l+k+1. An exit to length zero returns to the empty queue.

**Theorem 1.4 (Counts for a visit within a stage).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_stage_visit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_stage_visit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Starting at length a+d with a positive, a visit to run lengths a and b in that stage requires d matches and b mismatches. There are binomial(d+b,b) input words of length d+b. Stages include their entry and exclude their exit, so the visit count also applies for b equal to zero.

**Theorem 1.5 (Last-empty decomposition).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_ending_renewal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_ending_renewal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An input ending at a specified queue splits uniquely at the last prefix with empty queue. The remaining input has no positive-length return to empty. At fixed input length the count is a convolution, because concatenation of the two pieces is a bijection.

**Theorem 1.6 (Exact empty-queue count).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_ending_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_ending_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A signed nearest-neighbor walk can be encoded from the successive input bits by using the current head and the sign of the walk. Its absolute position is the queue length. The encoding is reversible, so at time 2t a balanced sign sequence counts an empty queue.

**Theorem 1.7 (Ballot bound for first-excursion visits).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_excursionEnding_le_ballot`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_excursionEnding_le_ballot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After the initial bit, positive queue lengths encode paths from one that avoid zero. Reflecting the steps through the first hit of zero pairs the excluded paths with paths starting at minus one. Either initial bit is available.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_ending_empty`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_ending_renewal`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_excursionEnding_le_ballot`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_stage_exit`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.card_stage_visit`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.reachable_twoRuns`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostGreedyQueue.step`
