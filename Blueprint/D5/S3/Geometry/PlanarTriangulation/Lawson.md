# Planar triangulations and diagonal flips

## Abstract

Full planar triangulations exist and any two are connected by diagonal flips.

**Theorem 1.1 (Lawson's theorem).**

Lean statement: `D5/S3/Geometry/PlanarTriangulation/Lawson.exists_and_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PlanarTriangulation/Lawson.exists_and_connected` (`✓ std3`). ∎

*Citation.* Charles L. Lawson (1972). *Transforming triangulations*. DOI: [10.1016/0012-365X(72)90093-3](https://doi.org/10.1016/0012-365X(72)90093-3). URL: <https://www.sciencedirect.com/science/article/pii/0012365X72900933>.

*Commentary.*

Consider a set of points in the real plane with Mathlib set cardinality at least three. This implies the set is finite. Assume every three distinct points are affinely independent. A full triangulation uses every vertex, covers the convex hull, and has the convex hull of the common vertices as the intersection of each pair of triangle hulls.

A full triangulation exists. Any two full triangulations of the same point set can be joined by a finite sequence of full triangulations. At each move the two triangles along one diagonal of a convex quadrilateral are replaced by the two along the other diagonal.

Choose generic lifting heights near the squared Euclidean norm. The small perturbation keeps all input vertices exposed, and the lower faces project to a full triangulation. Four lifted points are never coplanar, even when four projected points lie on a common circle.

The affine planes of the triangles define a height function over the hull. If a face plane is too high at a vertex, a segment from inside that triangle to the vertex meets a downward bend. Exposure of the four vertices at the bend guarantees that the two diagonals properly cross. The flip strictly lowers the height exactly in the interior of the exchanged quadrilateral. On its boundary, the two interpolants use the same convex weights. The height agrees everywhere else. Finiteness and the uniqueness of the lower triangulation give a path from each triangulation to the same terminal mesh.

## References

- Truth anchor: `D5/S3/Geometry/PlanarTriangulation/Lawson.exists_and_connected`
