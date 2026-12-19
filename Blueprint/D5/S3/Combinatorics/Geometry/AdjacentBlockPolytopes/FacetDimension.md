# Facet dimensions of adjacent block polytopes

## Abstract

The retained edge and coordinate supporting faces have affine codimension one.

**Theorem 1.1 (Retained-edge face dimension).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.retained_face_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.retained_face_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

The strict point on a retained edge lies in a relatively open subset of its supporting hyperplane. Every direction in the kernel of the edge sum admits a small step within this subset. Differences of such points span the kernel, which has codimension one.

**Theorem 1.2 (Coordinate face dimension).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.coordinate_face_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.coordinate_face_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Set the selected coordinate to zero and every other coordinate to the same sufficiently small positive value. All edge bounds have strict slack. In the coordinate hyperplane, this point has a relatively open neighborhood in the polytope, so the face has codimension one.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.coordinate_face_finrank`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.retained_face_finrank`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges](RetainedEdges.md)
