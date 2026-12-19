# Simple cycle edge sets

## Abstract

A simple cycle contributes its edge set once, regardless of its starting point and direction. A one-vertex separation gives a disjoint partition of these edge sets.

**Theorem 1.1 (A cycle stays on one side).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_support_at_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_support_at_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all vertices of a simple cycle belong to the union of the cut pieces, its support lies entirely on one side. Crossing from one side to the other and back would repeat the cut vertex.

**Theorem 1.2 (Realization of a cycle on a side).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_edges_at_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_edges_at_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose OneCut G a L R and let w be a simple closed walk in G whose support lies in L ∪ R. There is a side U equal to L or R, a vertex v of U, and a simple closed walk from v to v in G induced on U. Mapping its ordered edge list to ambient edges by the subtype inclusion gives the edge list of w.

**Definition 1.3 (Cycle edge sets).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycles`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This family consists of the edge sets of closed walks that are simple cycles.

**Definition 1.4 (Cycle edge sets of prescribed length).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cyclesOfLength`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cyclesOfLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Select the cycle edge sets of cardinality k. For a simple cycle its walk length equals the number of distinct edges.

**Definition 1.5 (The edge-set cactus condition).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.EdgeCactus`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.EdgeCactus` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Distinct simple-cycle edge sets are edge-disjoint.

**Theorem 1.6 (Cycle counts under isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_count_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_count_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Image under a graph isomorphism bijects the cycle edge sets of each prescribed cardinality.

**Theorem 1.7 (Cycle counts add across a cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_count_at_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_count_at_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite carrier covered by the pieces, the count at each length is the sum of the induced-side counts. The image families are disjoint since any shared edge would require two vertices in the intersection.

**Theorem 1.8 (The cactus condition at a cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.edgeCactus_at_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.edgeCactus_at_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the pieces cover the carrier, the ambient graph is an edge-set cactus exactly when both induced pieces are.

**Theorem 1.9 (The cactus condition under isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.edgeCactus_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.edgeCactus_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A graph isomorphism preserves and reflects disjointness of the cycle edge sets.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.EdgeCactus`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_count_at_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_count_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_edges_at_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycle_support_at_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cycles`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.cyclesOfLength`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.edgeCactus_at_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.edgeCactus_iso`
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments](MarkedAttachments.md)
