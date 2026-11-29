# The octagon frame

## Abstract

The regular octagon norm and its four-facet frame.

**Theorem 1.1 (Four unsigned facets).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.norm_le_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.norm_le_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The octagon norm is the maximum of the absolute evaluations along the four unsigned unit normals. Including the opposite normals gives the same norm as the maximum of eight signed evaluations.

**Theorem 1.2 (Frame identity).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.synthesize_facets`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.synthesize_facets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking half the sum of the four normal vectors weighted by their evaluations reconstructs the original point. The sum of their four rank-one matrices is twice the identity.

**Theorem 1.3 (Norm of synthesis).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.norm_synthesize_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.norm_synthesize_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A scalar vector with each coordinate in the unit interval synthesizes to a plane vector of octagon norm at most (1 + √2)/2.

**Theorem 1.4 (Conservation across two turns).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.signedFacet_split`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.signedFacet_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An incoming signed normal is the sum of the normal turned by 90 degrees and √2 times the normal turned by −45 degrees. This identity applies to every heading.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.norm_le_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.norm_synthesize_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.signedFacet_split`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane.synthesize_facets`
