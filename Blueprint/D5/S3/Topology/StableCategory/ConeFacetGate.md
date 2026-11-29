# Relative folds across several facets

## Abstract

Relative folds across several facets

**Theorem 1.1 (A missing trace has a minimal obstruction of bounded size).**

Lean statement: `D5/S3/Topology/StableCategory/ConeFacetGate.exists_minimal_facet_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/ConeFacetGate.exists_minimal_facet_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Choose one missing vertex per gate and then minimize the resulting obstruction by cardinality. The gate supports cover every vertex, so a singleton cannot be an obstruction.

**Theorem 1.2 (Marked minimal faces give a relative fold).**

Lean statement: `D5/S3/Topology/StableCategory/ConeFacetGate.relative_fence_of_marked_facet_obstructions`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/ConeFacetGate.relative_fence_of_marked_facet_obstructions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The trimmed cone still admits insertion of its apex. Its surviving trace on the common vertices lies in a retained facet because every minimal missing face there is marked. This gives the relative fence, including for interfaces coming from several dual ridges.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/ConeFacetGate.exists_minimal_facet_obstruction`
- Truth anchor: `D5/S3/Topology/StableCategory/ConeFacetGate.relative_fence_of_marked_facet_obstructions`
- Dependency: [D5/S3/Topology/StableCategory/ExceptionalEdgeCover](ExceptionalEdgeCover.md)
