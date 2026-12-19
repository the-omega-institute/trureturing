# Unoriented suppressed edges

## Abstract

Pair the two oriented strands using fixed-point-free reversal. Each pair is an individual core edge, so parallel edges and both loop orientations are retained.

**Definition 1.1 (Paired orientation coordinates).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

An edge together with one of two orientations bijects with an oriented strand.

**Theorem 1.2 (Representative orientation).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Orientation zero is the chosen representative.

**Theorem 1.3 (Opposite orientation).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Orientation one reverses the representative.

**Theorem 1.4 (Orientation reversal).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Reversing an oriented edge switches zero and one.

**Theorem 1.5 (Positive edge length).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLength_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLength_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every unoriented strand length is positive.

**Theorem 1.6 (Length transport).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.length_eq_edgeLength`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.length_eq_edgeLength` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The length of an oriented strand equals the length of its underlying core edge.

**Theorem 1.7 (Reversed tail).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.tail_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.tail_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The original head is the reversed tail.

**Theorem 1.8 (Reversed head).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.head_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.head_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The original tail is the reversed head.

**Theorem 1.9 (Expanded label application).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLabel_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLabel_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The expanded label is the actual dart at the given strand position.

**Theorem 1.10 (Incidence counts).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.card_outgoing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.card_outgoing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The number of oriented strands starting at a branch equals that vertex's degree in the original graph.

**Theorem 1.11 (Edge count).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.sum_edgeLength`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.sum_edgeLength` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The sum of core edge lengths equals the number of original graph edges.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.card_outgoing`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLabel_apply`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLength_pos`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.head_reverse`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.length_eq_edgeLength`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_one`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_reverse`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient_zero`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.sum_edgeLength`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.tail_reverse`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands](Strands.md)
