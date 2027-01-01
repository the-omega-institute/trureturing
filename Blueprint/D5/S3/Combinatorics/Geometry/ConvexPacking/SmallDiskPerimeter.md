# Exact geometric core for the six- and seven-disk minimum perimeter problem

## Abstract

SmallDiskPerimeter

The unrestricted minimum-perimeter cases n=6 and n=7 of Ayala Hoffmann and Henry Vilaxa (arXiv:2608.06513v1) and Forgotten Open Questions, question 3, have exact analytical sharp bounds and uniqueness. This native module checks the literal scaled triangular-ring separation and supporting sides, and the exact ordered-field support-chord midpoint and connector inequality. The global exposure of chords in arbitrary convex hulls, angular concavity classification, and Steiner perimeter reduction remain in the written proof. Earlier numerical configurations are credited to Kallrath and Frey (2019).

**Theorem 1.1 (Strict midpoint and half-length inequality for a support chord).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.strict_support_chord`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.strict_support_chord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strict midpoint and half-length inequality for a support chord.

**Theorem 1.2 (Literal Euclidean edge length dominates horizontal displacement).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.edge_horizontal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.edge_horizontal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal Euclidean edge length dominates horizontal displacement.

**Theorem 1.3 (Actual connector lengths give strict two-chord perimeter bound).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.two_chord_perimeter`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.two_chord_perimeter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual connector lengths give strict two-chord perimeter bound.

**Definition 1.4 (Exact scaled integer planar point).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.Point`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.Point` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact scaled integer planar point.

**Definition 1.5 (Four times the Euclidean squared separation).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.sep4`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.sep4` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four times the Euclidean squared separation.

**Definition 1.6 (Signed planar area determinant in scaled coordinates).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.orient`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.orient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Signed planar area determinant in scaled coordinates.

**Definition 1.7 (Central disk center).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.origin`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.origin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Central disk center.

**Definition 1.8 (Six literal triangular-lattice neighbors).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.ringPoint`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.ringPoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Six literal triangular-lattice neighbors.

**Definition 1.9 (Actual seven-center contact ring with center).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.clusterPoint`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.clusterPoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual seven-center contact ring with center.

**Definition 1.10 (Cyclic successor on six boundary centers).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.ringSucc`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.ringSucc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cyclic successor on six boundary centers.

**Definition 1.11 (Cyclic successor on five boundary centers).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.fiveSucc`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.fiveSucc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cyclic successor on five boundary centers.

**Definition 1.12 (Five consecutive triangular-lattice neighbors).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.fivePoint`

*Formalization.* `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.fivePoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Five consecutive triangular-lattice neighbors.

**Theorem 1.13 (All distinct seven-center pairs have unit minimum separation).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.cluster_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.cluster_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All distinct seven-center pairs have unit minimum separation.

**Theorem 1.14 (Six actual consecutive edges have unit squared length).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_edge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Six actual consecutive edges have unit squared length.

**Theorem 1.15 (Five actual consecutive edges have squared lengths one or three).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_edge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Five actual consecutive edges have squared lengths one or three.

**Theorem 1.16 (The center lies strictly on each inward side of the six-ring).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_strict_origin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_strict_origin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The center lies strictly on each inward side of the six-ring.

**Theorem 1.17 (The center lies strictly on each inward side of the five-ring).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_strict_origin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_strict_origin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The center lies strictly on each inward side of the five-ring.

**Theorem 1.18 (Every six-ring edge supports the entire ring).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every six-ring edge supports the entire ring.

**Theorem 1.19 (Every five-ring edge supports the entire ring).**

Lean statement: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every five-ring edge supports the entire ring.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.Point`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.clusterPoint`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.cluster_separation`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.edge_horizontal`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.fivePoint`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.fiveSucc`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_edge`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_strict_origin`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.five_ring_support`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.orient`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.origin`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.ringPoint`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.ringSucc`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.sep4`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_edge`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_strict_origin`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.six_ring_support`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.strict_support_chord`
- Truth anchor: `D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter.two_chord_perimeter`
