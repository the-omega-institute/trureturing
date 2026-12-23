# Canonical ordering of a near-triangulation

## Abstract

For a finite two-connected planar map of order n at least three, assume every nonouter facial orbit has length three and the designated outer orbit has a simple enumeration of length m at least three. There is a canonical ordering of order n whose final contour enumerates the prescribed upper outer boundary.

**Theorem 1.1 (Canonical ordering of a near-triangulation).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear.exists_canonicalOrdering_of_nearTriangulation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear.exists_canonicalOrdering_of_nearTriangulation` (`✓ std3`). ∎

*Citation.* David Eppstein, Michael T. Goodrich, Abraham M. Illickan (2024). *Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves with Bounded Curvature*. URL: <https://arxiv.org/abs/2410.12083>.

*Commentary.*

For a finite two-connected planar map of order n at least three, assume every nonouter facial orbit has length three and the designated outer orbit has a simple enumeration of length m at least three. There is a canonical ordering of order n whose final contour enumerates the prescribed upper outer boundary.

**Definition 1.2 (Canonical ordering and contours).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear.CanonicalOrdering`

*Formalization.* `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear.CanonicalOrdering` (`✓ std3`).

*Citation.* David Eppstein, Michael T. Goodrich, Abraham M. Illickan (2024). *Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves with Bounded Curvature*. URL: <https://arxiv.org/abs/2410.12083>.

*Commentary.*

A canonical ordering indexes vertices by a finite bijection, starts with a triangle, and records for each subsequent vertex two boundary positions and the intervening earlier neighbors. Its successive contours give the ordered boundary updates.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear.CanonicalOrdering`
- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear.exists_canonicalOrdering_of_nearTriangulation`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOrderPeel](CanonicalOrderPeel.md)
