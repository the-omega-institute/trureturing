# Degree-two continuation

## Abstract

In a finite connected simple graph of minimum degree at least two, a branch is a vertex of degree at least three.

**Definition 1.1 (The partial continuation bijection).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.continuation`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.continuation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Arrival at a degree-two head determines its unique nonreversing departure. Reversing before and after continuation yields its inverse.

**Theorem 1.2 (Reversal of a continuation step).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Reversing the two darts of a legal degree-two step produces the reverse step.

**Theorem 1.3 (Advance performs a continuation).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

At a degree-two head, advance satisfies the defining Step relation.

**Theorem 1.4 (Uniqueness of advance).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every Step from a given dart has the same next dart as advance.

**Theorem 1.5 (Every dart reaches a branch).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_hits_branch`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_hits_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Given connectedness, minimum degree at least two and an existing branch, the finite set of trapped darts would be closed under continuation and force a trapped branch, a contradiction.

**Theorem 1.6 (Degree excess bounds the branch count).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.branch_card_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.branch_card_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

If the edge count exceeds the vertex count, the number of branches is positive and at most twice the edge surplus.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_eq`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_hits_branch`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.advance_step`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.branch_card_bounds`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.continuation`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.reverse`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric](SourceMetric.md)
