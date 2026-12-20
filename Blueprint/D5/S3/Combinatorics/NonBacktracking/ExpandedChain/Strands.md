# Oriented strands

## Abstract

A strand starts with a dart leaving a branch and ends at the first subsequent branch head. Its length counts the darts, including the terminal dart.

**Theorem 1.1 (Initial dart).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.atIndex_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.atIndex_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The zeroth position is the original dart.

**Theorem 1.2 (Terminal head).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.terminal_head`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.terminal_head` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The first terminal position has branch head.

**Theorem 1.3 (Internal continuation).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.step_atIndex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.step_atIndex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Each step before the terminal position is a legal degree-two continuation.

**Theorem 1.4 (Internal degree).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.internal_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.internal_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A positive position through the terminal position has degree-two tail.

**Theorem 1.5 (Reversed positions).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_segment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_segment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Reversing a segment and advancing k times reaches the reverse of the original dart at the reflected position.

**Theorem 1.6 (Positive strand length).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.length_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.length_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every strand contains its first dart.

**Theorem 1.7 (Reversed terminal index).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.terminal_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.terminal_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Reversal preserves the terminal index.

**Theorem 1.8 (Reversed length).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.length_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.length_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The two orientations of a strand have the same length.

**Theorem 1.9 (Involution of oriented strands).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Reversal twice returns the starting dart of the strand.

**Theorem 1.10 (Fixed-point-free reversal).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A strand cannot equal its reverse, including a strand that returns to its own branch.

**Definition 1.11 (Dart coordinates).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.label`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.label` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The disjoint union of strand positions is equivalent to all actual graph darts.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.atIndex_zero`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.internal_tail`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.label`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.length_pos`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.length_reverse`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_involutive`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_ne`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_segment`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.step_atIndex`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.terminal_head`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.terminal_reverse`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression](Suppression.md)
