# Directed strands

## Abstract

A start dart leaves a branch. Its length is one more than the first index at which continuation reaches a branch head.

**Theorem 1.1 (Reversing a finite segment).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_segment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_segment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A prefix ending at index n at or before the first branch head can be traversed from the reversed final dart. At index k up through n, the new dart is the reverse of the original dart at index n minus k.

**Theorem 1.2 (Strand reversal is involutive).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reversing a strand starts at the reversal of its terminal dart. Applying this operation twice gives the original start.

**Theorem 1.3 (The two strand orientations are distinct).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed strand would have a central self-reverse dart or a central step reversing its preceding dart.

**Definition 1.4 (Strand positions biject with the graph darts).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.label`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.label` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The position in a strand is recovered by iterating the reversed dart back to its first branch. The terminal rule gives the unique original start and position for each dart.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.label`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_involutive`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_ne`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.reverse_segment`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression](Suppression.md)
