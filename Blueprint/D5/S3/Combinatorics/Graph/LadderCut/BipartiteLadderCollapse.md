# Free pairs and the two labeled cycles

## Abstract

The neighborhood triangles collapse onto two labeled cycles.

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

**Definition 1.3 (The two cycle complexes).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycles`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The nonempty faces are precisely the subsets of the same-color successor edges. For n ≥ 5 this gives one n-cycle in each color.

**Definition 1.4 (Elementary free-pair sequence).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.collapseToCycles`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.collapseToCycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each rail-neighbor pair lies in a unique original neighborhood triangle. Removing an earlier pair deletes no other triangle. The sequence removes each pair and its triangle and leaves exactly the same-color successor edges and their vertices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.collapseToCycles`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycleNext`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cyclePair`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.cycles`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder](BipartiteLadder.md)
- Dependency: [D5/S3/Geometry/FiniteRelativeSimplicialCollapse](../../../Geometry/FiniteRelativeSimplicialCollapse.md)
