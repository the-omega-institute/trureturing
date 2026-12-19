# Edges of the suppressed core

## Abstract

The two orientations of each core edge are the two strands in one reversal pair. Each pair has its own edge index, including parallel edges and loops.

**Definition 1.1 (Edge and orientation indices).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose the lower-ranked start dart in each pair using a finite enumeration. Orientation zero uses that dart and orientation one uses its reverse strand.

**Definition 1.2 (Expanded-chain dart labels).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLabel`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index an original dart by its oriented core edge and a position strictly less than that core edge's length. Both orientations use the same length.

**Theorem 1.3 (Branch degrees are preserved).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.card_outgoing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.card_outgoing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number of starts with a given branch tail equals the original degree of that vertex. A core loop contributes two starts.

**Theorem 1.4 (The sum of lengths counts the original edges).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.sum_edgeLength`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.sum_edgeLength` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The expanded-chain labeling counts each graph edge in both directions. The sum over one length per reversal pair is the original edge cardinality.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.card_outgoing`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.edgeLabel`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.orient`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.sum_edgeLength`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands](Strands.md)
