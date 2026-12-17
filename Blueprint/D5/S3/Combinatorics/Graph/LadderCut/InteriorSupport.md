# Interior support in the ladder

## Abstract

Column starts and local boundary losses determine whether an earlier surviving vertex supports a distinguished deletion.

**Definition 1.1 (Incoming boundary loss).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/InteriorSupport.incomingLoss`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/InteriorSupport.incomingLoss` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indicator is one when the predecessor boundary index belongs to the lost boundaries of the deletion, and zero otherwise. At width two the predecessor and successor columns coincide, while the incoming and outgoing boundary indices are distinct.

**Theorem 1.2 (Exact support criterion).**

$$\forall (n : \mathbb{N}), [\operatorname{NeZero}\left(n\right)], \forall (t : Bool), \forall (h : 2 \le n), \forall (d : \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right)), \forall (v : \operatorname{Vertex}\left(n\right)), \forall (P : \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right)), \left(\neg (v \in d)\right) \Rightarrow \left((\forall (r : Bool), \neg ((\operatorname{next}\left(\operatorname{fst}\left(v\right)\right), r) \in d)) \Rightarrow \left(2 \le \operatorname{card}\left(P\right) \Rightarrow \left(\left(\neg (v \in P)\right) \Rightarrow \left((\forall (w : \operatorname{Vertex}\left(n\right)), w \in P \Rightarrow \left(\neg (w \in d)\right)) \Rightarrow ((\exists w \in \operatorname{Vertex}\left(n\right),\; w \in P \land \left(\left(\neg \operatorname{Connected}\left(\operatorname{rowSurvivorGraph}\left(t, h, \operatorname{insert}\left(v, d\right)\right)\right)\right) \land \left(\neg \operatorname{Connected}\left(\operatorname{rowSurvivorGraph}\left(t, h, \operatorname{insert}\left(w, d\right)\right)\right)\right)\right)) \Leftrightarrow (2 \le \operatorname{startCount}\left(t, h, d\right) \lor (\operatorname{startCount}\left(t, h, d\right) = 1 \land \left(\operatorname{incomingLoss}\left(t, h, d, v\right) = 1 \land (\exists w \in \operatorname{Vertex}\left(n\right),\; w \in P \land \operatorname{occupancyLoss}\left(d, w\right) < \operatorname{card}\left(\operatorname{lostBoundaries}\left(t, h, d, w\right)\right))\right))))\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/InteriorSupport.interior_support_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The seam parameter ranges over the circular and Möbius row graphs. The first coordinate of a vertex is its column. The set P supplies at least two surviving candidates distinct from v. A candidate supports v if each of the two separate single deletions from d leaves a disconnected survivor graph.

The full successor column provides two more surviving vertices, so either deletion leaves a nonempty graph. Deleting v loses its outgoing boundary exactly when its column becomes empty. This cancels the occupancy loss in the start-count update, leaving just the incoming boundary loss.

At zero starts there is no support. At one start, v must lose its incoming boundary and a candidate must lose strictly more boundaries than occupied columns. At two or more starts, deleting v still leaves at least two starts. Two different candidate deletions cannot both reconnect the graph because their induced complements cover the original survivor set and share v.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/InteriorSupport.incomingLoss`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/InteriorSupport.interior_support_iff`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate](ColumnStartUpdate.md)
