# Worst-case reflexivity by weighted closed walks

## Abstract

The attained worst-case reflexivity of planar point sets by a weighted closed-walk scan.

**Theorem 1.1 (The upper bound and an attaining point set for every size).**

$$\forall n \in \mathbb{N},\; 3 \le n \Rightarrow \left(\operatorname{Upper}\left(n, \operatorname{V}\left(n\right)\right) \land \operatorname{Lower}\left(n, \operatorname{V}\left(n\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/WeightedReflexivity/ExactFormula.exact_worst_case` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least three, let R = 2^(2^(80n)). The value V(n) is the weighted-walk scan at grid width 128R². The scan sums over labelled placements in the closed integer grid. It uses the placements with label zero uniquely leftmost and every ordered triple of distinct labels having nonzero determinant. The radix is (w+1)^(2n) + 2^(n²)n^n + 1. At each placement the walk weight is the absolute value of a sum over planar, reversal-closed arc sets. For each such set the trace of the nth step-matrix power is summed by inclusion–exclusion over allowed vertex sets. A positive turn has weight b², a negative turn at zero has weight zero, and another negative turn has weight one. The scan takes the base-b² integer logarithm of the sum of integer quotients b^(2n+1) divided by the placement weights.

Upper(n,k) asserts that every labelled injective real plane point family of size n with nonzero determinants on triples of distinct labels admits a cyclic ordering whose distinct open edges are disjoint and whose reflex count is at most k. Lower(n,k) gives a point family meeting the same general-position condition. It admits at least one such ordering and every such ordering has reflex count at least k. The reflex count uses the turn determinant multiplied by the signed doubled area. Thus the two bounds together give attainment.

Inclusion–exclusion retains the closed walks using every vertex, which visit each label once as they have length n. The planar arc test agrees with proper segment crossing for four distinct labels. A vertical sweep of the polygon determines the sign of its area from the turn at its unique leftmost vertex. This is the test used to keep positive orientations in the walk sum. The radix separates the largest turning exponent from the number of terms and decodes the largest minimum reflex count on the grid.

A slope ordering from a leftmost point provides an admissible polygonalization. After a shear and scaling, a finite system of integer quadratic inequalities records unit margins for the leftmost label and every determinant sign. Regularization produces stationary equations with fifth-power leading terms. Finite monomial reduction, a characteristic polynomial, and the Cauchy root bound provide a feasible point in the explicit radius. Grid rounding preserves the inequalities' signs, so the grid computation covers all real input families and supplies the attaining family.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/WeightedReflexivity/ExactFormula.exact_worst_case`
