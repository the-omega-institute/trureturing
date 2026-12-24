# Monochromatic empty triangles

## Abstract

An explicit five-fourths lower bound for monochromatic empty triangles.

**Theorem 1.1 (The five-fourths lower bound).**

$$\forall X,f, \operatorname{G}\left(X, f\right) \implies \frac{\operatorname{card}\left(X\right)^{\frac{5}{4}}}{96} \le \operatorname{M}\left(X, f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/MonochromaticEmptyTriangles.monochromatic_empty_triangles_five_fourths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oswin Aichholzer, Ruy Fabila-Monroy, David Flores-Peñaloza, Thomas Hackl, Clemens Huemer, Jorge Urrutia (2008). *Empty Monochromatic Triangles*. URL: <https://cccg.ca/proceedings/2008/paper18.pdf>.

*Commentary.*

The hypothesis G(X,f) says that X is a finite set of at least 65536 points in the real plane with no three collinear and that f assigns one of two colors to each point. M(X,f) counts unordered triples in X whose three colors are equal and whose closed convex hull contains exactly those three points of X.

In a single-color convex hull, sort the extreme points by their rays from the leftmost extreme point. The fan divides the hull into triangles. In each triangle, two interior points are comparable in at least two of the three orders given by containment of their triangles over an edge. A rank argument produces a chain of length at least the square root of the number of interior points. Inserting the chain yields two new cells per point while keeping an original extreme vertex in each cell.

An opposite-color point can block at most one triangle in each anchored fan. Combine the resulting discrepancy estimate with the triangles that meet an extreme vertex at each convex peeling step. The bound here keeps the explicit constants from the credited Lean layer-counting reduction. Theorem 4 of the paper states the asymptotic lower bound.

## References

- Truth anchor: `D5/S3/Geometry/Convex/MonochromaticEmptyTriangles.monochromatic_empty_triangles_five_fourths`
