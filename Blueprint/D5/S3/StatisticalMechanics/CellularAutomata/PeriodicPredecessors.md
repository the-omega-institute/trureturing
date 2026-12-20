# Periodic Predecessors and Closed Labeled Walks

## Abstract

A radius-one predecessor on a periodic ring gives a closed walk of overlapping pairs.

**Theorem 1.1 (Predecessors are equivalent to closed walks with the target labels).**

$$\forall A \in Type,\; \forall n \in \mathbb{N},\; \forall f \in A \to \left(A \to \left(A \to A\right)\right),\; \forall t \in \operatorname{Fin}\left(n+1\right) \to A,\; (\exists x \in \operatorname{Fin}\left(n+1\right) \to A,\; \forall i \in \operatorname{Fin}\left(n+1\right),\; \operatorname{f}\left(\operatorname{x}\left(\operatorname{prev}\left(i\right)\right), \operatorname{x}\left(i\right), \operatorname{x}\left(\operatorname{next}\left(i\right)\right)\right) = \operatorname{t}\left(i\right)) \Leftrightarrow (\exists v \in \operatorname{Fin}\left(n+1\right) \to A \times A,\; \forall i \in \operatorname{Fin}\left(n+1\right),\; \operatorname{snd}\left(\operatorname{v}\left(i\right)\right) = \operatorname{fst}\left(\operatorname{v}\left(\operatorname{next}\left(i\right)\right)\right) \land \operatorname{f}\left(\operatorname{fst}\left(\operatorname{v}\left(i\right)\right), \operatorname{snd}\left(\operatorname{v}\left(i\right)\right), \operatorname{snd}\left(\operatorname{v}\left(\operatorname{next}\left(i\right)\right)\right)\right) = \operatorname{t}\left(i\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicPredecessors.predecessor_iff_labeled_closed_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let C be the set of cell indices, with n plus one cells. The successor and predecessor of a cell are its next and previous indices modulo the number of cells. The rule f takes the left, center and right symbols in that order. The function t assigns the target label to each cell.

A predecessor x yields the vertex consisting of the previous symbol and the current symbol. The neighboring pairs overlap and the edge label is the target symbol. Conversely, take the second component of each vertex as the source symbol. The overlap at the previous vertex identifies the left symbol and the edge label gives the desired update.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicPredecessors.predecessor_iff_labeled_closed_walk`
- Dependency: [D5/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns](Rule110/PeriodicColumns.md)
