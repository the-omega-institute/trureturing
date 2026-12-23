# Starting columns and survivor components

## Abstract

Starting columns detect disconnection after arbitrary vertex deletions in the circular or Möbius ladder.

**Definition 1.1 (Starting columns).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts.ColumnStart`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts.ColumnStart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For either seam and n ≥ 2, a start is an occupied column whose preceding boundary has no surviving rail. A boundary is joined when a vertex in one of its columns is adjacent to a vertex in the other and both survive. For n = 2 the two boundary indices refer to the same pair of columns.

**Definition 1.2 (Components at a missing boundary).**

$$\forall n \in Nat,\; 2 \le n \Rightarrow \left(\forall t \in Bool,\; \forall d \in \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right),\; \forall o \in \operatorname{Fin}\left(n\right),\; \left(\neg \operatorname{railJoined}\left(t, d, \operatorname{prev}\left(o\right)\right)\right) \Rightarrow \operatorname{Equiv}\left(\operatorname{ColumnStart}\left(t, d\right), \operatorname{ConnectedComponent}\left(\operatorname{rowSurvivorGraph}\left(t, d\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts.columnStartEquivRowComponent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cut at the boundary preceding the chosen origin. The forward map takes a start to its component, using the equivalence from contracting the surviving rungs. The inverse picks the occupied column of least rotated index in the projected component. The origin has no incoming rail by the choice of cut. Elsewhere a surviving incoming rail would give an earlier column in the same component. If a start lay later than the minimum, interval reachability would force a rail into that start.

**Theorem 1.3 (Disconnection after deletion).**

$$\forall n \in Nat,\; 2 \le n \Rightarrow \left(\forall t \in Bool,\; \forall d \in \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right),\; \left(\neg \operatorname{Connected}\left(\operatorname{rowSurvivorGraph}\left(t, d\right)\right)\right) \Leftrightarrow (\operatorname{IsEmpty}\left(\operatorname{RowSurvivor}\left(d\right)\right) \lor (\exists a \in \operatorname{ColumnStart}\left(t, d\right),\; \exists b \in \operatorname{ColumnStart}\left(t, d\right),\; a \ne b))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts.row_not_connected_iff_empty_or_two_column_starts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When every boundary retains a rail, all columns are occupied and the survivor graph is connected. Otherwise the starts index the components. The graph fails to be connected exactly when no vertex survives or two distinct starts exist. The support checker's intact successor column guarantees a surviving vertex in its application.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts.ColumnStart`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts.columnStartEquivRowComponent`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts.row_not_connected_iff_empty_or_two_column_starts`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns](FourDeletionColumns.md)
