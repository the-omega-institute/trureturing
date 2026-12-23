# Literal sorted edge stars and endpoint fibres

## Abstract

Literal sorted edge stars and endpoint fibres.

**Theorem 1.1 (Within each literal owner star the generated endpoint seam fibers are the two vertex labels).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.actual_endpoint_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.actual_endpoint_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing carrier inventory supplies the interleaved sectors of each owner row. The seam relation consists of actual face moves across either of its two faces, with both sectors in that row and the vertex label preserved. The frozen two-step orbit audit and row partition imply connectivity of the owner sectors, and the intermediate face moves connect the remaining sectors. Consequently any two flags in one literal owner row with the first label in the complementary pair belong to the generated equivalence class exactly when the labels agree. Identifying this combinatorial endpoint relation with the geometric seam quotient is an additional obligation.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.actual_endpoint_fibers`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin](../PhysicalCap/CFMPActualLowerMargin.md)
