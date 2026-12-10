# A loss of two determines one opposite-sign pair

## Abstract

Exact cancellation in signed incidence rows

**Theorem 1.1 (Delete one opposite-sign pair while preserving every row).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_signed_incidence_normal_form`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_signed_incidence_normal_form` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the number of signed incidences exceeds the total absolute row mass by two, one row contains both signs. Its minority has size one. Removing a positive incidence and a negative incidence from that row preserves every signed count and aligns every remaining incidence with its row sign.

**Theorem 1.2 (The cancelled triangles leave four distinct sides).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_triangle_quadrilateral`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_triangle_quadrilateral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the incidence labels are triangles containing their row edge, the two erased triangles intersect precisely in the cancelled edge. Each triangle adds a different vertex to that edge. The four other edges form the resulting quadrilateral and are pairwise distinct.

**Theorem 1.3 (The four sides carry one unit circulation).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_oriented_quadrilateral`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_oriented_quadrilateral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conservation at the two endpoints of the cancelled diagonal forces the same signed coefficient along the four cyclic sides. The resulting cycle has unit coefficients, and its orientation is determined by the original coefficient on the diagonal.

In the rooted (12,18) height configuration for Hong–Wu–Xia Problem 2, the triangles supply 3b+6 incidences and their boundary has absolute mass 3b+4. The distinguished row is an unoccupied pair face. The two cancelling triangles share the corresponding diagonal, reducing the rest of the endpoint search to aligned incidences.

https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7601714119

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_oriented_quadrilateral`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_signed_incidence_normal_form`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignedIncidenceCancellation.loss_two_triangle_quadrilateral`
