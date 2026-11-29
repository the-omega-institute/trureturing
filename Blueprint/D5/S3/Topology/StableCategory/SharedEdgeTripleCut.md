# Cutting six cycles using two triples of centres

## Abstract

Cutting six cycles using two triples of centres

**Theorem 1.1 (Two triples sharing edges give a one-ridge partition or five centres through one vertex).**

Lean statement: `D5/S3/Topology/StableCategory/SharedEdgeTripleCut.exists_common_vertex_or_single_ridge_of_shared_edge_triples`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/SharedEdgeTripleCut.exists_common_vertex_or_single_ridge_of_shared_edge_triples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Two common edges meeting at a vertex put that vertex in the union of the two triples. If the triples share two centres, the common edges coincide and a crossing adjacency supplies a fifth centre. Disjoint common edges force the triples to partition the six centres, and every crossing overlap uses their union as the ridge. The Library uses the single-ridge interface to extend an arbitrary binary colouring of an entering facet.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/SharedEdgeTripleCut.exists_common_vertex_or_single_ridge_of_shared_edge_triples`
