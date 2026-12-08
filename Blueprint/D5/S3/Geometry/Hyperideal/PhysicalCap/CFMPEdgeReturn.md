# Edge return of oriented hyperideal seam unfoldings

## Abstract

Edge return of oriented hyperideal seam unfoldings

**Theorem 1.1 (The edge-normal Gram has the physical angle numerator).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.normal_entries`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.normal_entries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Project both incident face rays away from the common two-endpoint Gram. The three residual entries have the same positive denominator. Their normalized mixed entry is exactly the physical cosine quotient, with its sign retained.

**Theorem 1.2 (The actual omitted-coordinate sign fixes the normal map).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.from_metric_side`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.from_metric_side` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Gram isometry carries the outgoing ray to the incoming ray and carries its perpendicular to the correct side. The sign of the omitted coordinate distinguishes the actual continuation from the other orthogonal completion.

**Theorem 1.3 (A full sector turn has trivial axial-normal return).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.metric_side_ring`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.metric_side_ring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Angular increments add under successive seam maps. One genuine full turn removes the normal rotation. Both axial coordinates are fixed at every step, so no residual longitudinal translation or reversal remains. This statement is not a global metric quotient theorem.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.from_metric_side`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.metric_side_ring`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn.normal_entries`
