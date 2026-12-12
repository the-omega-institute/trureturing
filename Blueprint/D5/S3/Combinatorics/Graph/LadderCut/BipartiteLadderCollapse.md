# Free pairs and the two labeled cycles

## Abstract

The neighborhood triangles collapse in exactly 2n elementary steps onto two labeled cycles.

**Definition 1.1 (Successor on the retained edges).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycleNext`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycleNext` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Advance one column and keep the bipartition color. A rail step followed by a rung step has precisely this effect.

**Definition 1.2 (Retained edge).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cyclePair`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cyclePair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An edge joins a vertex to its same-color successor.

**Theorem 1.3 (Exact return times).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], \forall v \in \operatorname{Vertex}\left(n\right),\; \forall k \in Nat,\; \operatorname{iterate}\left(cycleNext, k, v\right) = v \Leftrightarrow \operatorname{divides}\left(n, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycle_return_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After k steps the column has advanced by k modulo n and the color is unchanged. The vertex returns exactly when n divides k.

**Definition 1.4 (A turn enumerates the color class).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.orbitLabels`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.orbitLabels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

From a starting vertex, translate each offset in Fin n by its column. Subtraction recovers the offset from any vertex of the same color.

**Theorem 1.5 (Orbit labels agree with successive steps).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], \forall v \in \operatorname{Vertex}\left(n\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; \operatorname{val}\left(\operatorname{orbitLabels}\left(v, j\right)\right) = \operatorname{iterate}\left(cycleNext, \operatorname{val}\left(j\right), v\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.orbitLabels_eq_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vertex at offset j is the j-fold iterate of the retained-edge successor. Together with the color-class bijection, this identifies the two actual collections of vertex labels.

**Definition 1.6 (The two cycle complexes).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycles`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The nonempty faces are precisely the subsets of the same-color successor edges. For n ≥ 5 this gives one n-cycle in each color.

**Definition 1.7 (Elementary free-pair sequence).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.collapseToCycles`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.collapseToCycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each rail-neighbor pair lies in a unique original neighborhood triangle. Removing an earlier pair deletes no other triangle. The sequence removes each pair and its triangle and leaves exactly the same-color successor edges and their vertices.

**Theorem 1.8 (Exact count and lower faces).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], \forall h \in 5 \le n,\; \operatorname{length}\left(\operatorname{pairs}\left(\operatorname{collapseToCycles}\left(h\right)\right)\right) = 2 \cdot n \land \operatorname{toFinset}\left(\operatorname{map}\left(lower, \operatorname{pairs}\left(\operatorname{collapseToCycles}\left(h\right)\right)\right)\right) = \operatorname{image}\left(railPair, \operatorname{univ}\left(\operatorname{Vertex}\left(n\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.collapseToCycles_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected sequence has length 2n. The set of its lower faces is the image of all original vertices under the rail-neighbor pair map.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.collapseToCycles`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.collapseToCycles_pairs`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycleNext`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cyclePair`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycle_return_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycles`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.orbitLabels`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.orbitLabels_eq_iterate`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder](BipartiteLadder.md)
- Dependency: [D5/S3/Geometry/FiniteRelativeSimplicialCollapse](../../../Geometry/FiniteRelativeSimplicialCollapse.md)
