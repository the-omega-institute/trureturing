# Successor cutoffs for two increasing position blocks

## Abstract

Coloring labels by their position block gives exact tests for one-line decreasing patterns of lengths three and four.

**Definition 1.1 (Ordinary edges in label order).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.OrdinaryEdge`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.OrdinaryEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An ordinary edge joins a smaller label to a larger label of the same color, with no intervening label of that color.

**Definition 1.2 (A long internal run of one color).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.HasLongInternalRun`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.HasLongInternalRun` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In increasing label order, a run is long and internal when it contains at least two labels and is bounded on each side by a label of the opposite color.

**Theorem 1.3 (Inverted ordinary edges and internal runs).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_inversion_iff_longInternalRun`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_inversion_iff_longInternalRun` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two ordinary edges with increasing source labels and decreasing destination labels exist exactly when there is a long internal run. The two ends of the outer edge bound the run, and its first two labels give the inner edge.

**Definition 1.4 (Coloring labels by their blocks).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.positionColor`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.positionColor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A label is colored true if its position is strictly before the cut and false if its position is at or after the cut.

**Theorem 1.5 (Ordinary edges are adjacent within a block).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_position_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_position_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the two position blocks of a permutation word are each strictly increasing. The labels at positions i and j form an ordinary edge exactly when j is one position after i and both labels have the same color.

**Theorem 1.6 (An ordinary edge gives a cyclic successor).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_position_successor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_position_successor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a nonempty permutation word increasing within each position block, the destination of an ordinary edge is the cyclic successor of its source. The edge joins adjacent positions within one block.

**Theorem 1.7 (Detecting an inverted ordinary successor pair).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.successorEdge_inversion_iff_longInternalRun`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.successorEdge_inversion_iff_longInternalRun` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a nonempty permutation word increasing within each position block, an inverted pair of ordinary successor edges exists exactly when the color string in label order has a long internal run. The pair has increasing source labels and decreasing successors.

**Definition 1.8 (A right-block label below a left-block label).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.PositionColorCrosses`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.PositionColorCrosses` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The crossing condition holds if a false label is smaller than some true label. Under the position coloring this puts a right-block label before a left-block label in increasing label order.

**Theorem 1.9 (Exact cutoffs for decreasing triples and quadruples).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.positionBlock_successor_cutoffs`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.positionBlock_successor_cutoffs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a nonempty permutation word begin at zero and be strictly increasing within each position block. Its successor permutation has a one-line decreasing triple exactly when there is a long internal run, or when the maximum label lies in the right block and a right-block label is smaller than a left-block label. It has a decreasing quadruple exactly when there is a long internal run and the maximum label lies in the right block. The same criteria cover a singleton word and cuts with an empty block.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.HasLongInternalRun`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.OrdinaryEdge`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.PositionColorCrosses`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_inversion_iff_longInternalRun`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_position_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.ordinaryEdge_position_successor`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.positionBlock_successor_cutoffs`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.positionColor`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.successorEdge_inversion_iff_longInternalRun`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification](ArcherAvoiderClassification.md)
