# A potential order charges uncovered triangles to opposing incidences

## Abstract

A global cancellation bound for triangles avoiding occupied edges

**Theorem 1.1 (The number of uncovered triangles is at most the cancellation budget).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/VacantTriangleCancellationBound.card_uncovered_le_cancellation_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/VacantTriangleCancellationBound.card_uncovered_le_cancellation_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Order vertices by nondecreasing potential and keep the cyclic orientation of each triangle. On a vacant edge the signed incidence is the potential at the first endpoint minus the potential at the second. Hence the forward count is the minority. A triangle has a forward edge because three distinct vertices cannot decrease around a cycle. The forward incidence sets on vacant edges cover all triangles that avoid occupied edges. Their total cardinality bounds the cover.

For the rooted (12,18) height configuration of the order-102 Huang problem, the four singleton coefficients define the potential on vacant pair faces. The boundary loses two incidences, so at most one selected triangle can avoid all selected pair faces.

https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7602503147

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/VacantTriangleCancellationBound.card_uncovered_le_cancellation_budget`
