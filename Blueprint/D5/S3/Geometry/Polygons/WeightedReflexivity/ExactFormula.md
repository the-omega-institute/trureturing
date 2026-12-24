# Worst-case reflexivity by weighted closed walks

## Abstract

The attained worst-case reflexivity of planar point sets by a weighted closed-walk scan.

**Theorem 1.1 (The upper bound and an attaining point set for every size).**

$$\forall n \in \mathbb{N},\; 3 \le n \Rightarrow \left(\operatorname{Upper}\left(n, \operatorname{V}\left(n\right)\right) \land \operatorname{Lower}\left(n, \operatorname{V}\left(n\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/WeightedReflexivity/ExactFormula.exact_worst_case` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least three, let R = 2^(2^(80n)). The value V(n) is the weighted-walk scan at grid width 128R². The scan sums over labelled placements in the closed integer grid. It uses the placements with label zero uniquely leftmost and every ordered triple of distinct labels having nonzero determinant. The radix b is (w+1)^(2n) + 2^(n²)n^n + 1. At each placement the walk weight is the absolute value of a sum over loopless, reversal-closed arc sets with no crossing between two arcs on four distinct labels.

The step matrix for an arc set and an allowed vertex set gives zero weight unless both arcs are in the arc set, the first ends where the second starts, the next vertex differs from the previous one, and the middle vertex is in the allowed vertex set. For such a step a positive turn weighs b². A negative turn at label zero weighs zero, and any other negative turn weighs one. The walk sum takes the trace of the nth power of this matrix, with the sign (-1)^(n-|A|) for each allowed vertex set A. The scan takes the base-b² integer logarithm of the sum of integer quotients b^(2n+1) divided by the placement weights.

Upper(n,k) asserts that every labelled injective real plane point family of size n with nonzero determinants on triples of distinct labels admits a cyclic ordering whose distinct open edges are disjoint and whose reflex count is at most k. Lower(n,k) gives a point family meeting the same general-position condition. It admits at least one such ordering and every such ordering has reflex count at least k. A vertex contributes to the reflex count exactly when its turn determinant times the signed doubled area is strictly negative. The two bounds together give attainment.

Inclusion–exclusion retains the closed walks using every vertex, which visit each label once as they have length n. The planar arc test agrees with proper segment crossing for four distinct labels. A vertical sweep of the polygon determines the sign of its area from the turn at its unique leftmost vertex. This is the test used to keep positive orientations in the walk sum. The radix separates the largest turning exponent from the number of terms and decodes the largest minimum reflex count on the grid.

A slope ordering from a leftmost point provides an admissible polygonalization. After a shear and scaling, a finite system of integer quadratic inequalities records unit margins for the leftmost label and every determinant sign. Regularization produces stationary equations with fifth-power leading terms. Finite monomial reduction, a characteristic polynomial, and the Cauchy root bound provide a feasible point in the explicit radius. Grid rounding keeps label zero strictly leftmost and preserves every orientation determinant sign. The grid computation therefore covers all real input families and supplies the attaining family.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/WeightedReflexivity/ExactFormula.exact_worst_case`
