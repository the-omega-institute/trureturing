# Updating the number of column starts

## Abstract

Local occupancy and rail losses determine the change in ladder starts after one vertex deletion.

**Definition 1.1 (Executable start count).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.startCount`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.startCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Filter the occupied column indices to those with no surviving rail across the incoming boundary, then count them.

**Definition 1.2 (Lost boundaries).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.lostBoundaries`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.lostBoundaries` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a vertex in column i, test the two cyclic boundary indices prev(i) and i. Keep an index if it had a surviving rail before the deletion and has none afterward. At n = 2 the two indices are distinct and each contributes when lost, even when they refer to the same graph edge.

**Definition 1.3 (Occupancy loss).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.occupancyLoss`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.occupancyLoss` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a surviving vertex, the occupancy loss is one if its column is empty after deletion and zero otherwise.

**Theorem 1.4 (Cardinality of the start subtype).**

$$\forall n \in Nat,\; 2 \le n \Rightarrow \left(\forall t \in Bool,\; \forall d \in \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right),\; \operatorname{card}\left(\operatorname{ColumnStart}\left(t, d\right)\right) = \operatorname{startCount}\left(t, d\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.natCard_columnStart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A member of the filtered set supplies both proofs required by the subtype. The equivalence in the other direction takes the underlying column index.

**Theorem 1.5 (One surviving vertex is deleted).**

$$\forall n \in Nat,\; 2 \le n \Rightarrow \left(\forall t \in Bool,\; \forall d \in \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right),\; \forall v \in \operatorname{Vertex}\left(n\right),\; \left(\neg v \in d\right) \Rightarrow \operatorname{card}\left(\operatorname{ColumnStart}\left(t, \operatorname{insert}\left(v, d\right)\right)\right)+\operatorname{occupancyLoss}\left(d, v\right) = \operatorname{card}\left(\operatorname{ColumnStart}\left(t, d\right)\right)+\operatorname{card}\left(\operatorname{lostBoundaries}\left(t, d, v\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.columnStart_insert` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cyclic successor bijects the joined outgoing boundaries with the occupied columns that have a joined incoming boundary. The remaining occupied columns are the starts. Deletion can remove occupancy only at the chosen column and can remove a joined boundary only at one of its two incident indices. Subtracting the joined-boundary count from the occupied-column count before and after deletion gives the equality, including when the last surviving vertex is deleted.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.columnStart_insert`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.lostBoundaries`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.natCard_columnStart`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.occupancyLoss`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.startCount`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts](ColumnStarts.md)
