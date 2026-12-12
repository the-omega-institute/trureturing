# The boundary image and the entire affine fiber

## Abstract

Simultaneous mod-three seam compatibility in Q9

**Theorem 1.1 (Three compatibility equations describe the actual image).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams.exists_boundary_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams.exists_boundary_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over ZMod 3, prescribe lower data Y of degree k and upper data Z of degree k+2. There exists a word F of degree k+1 with D F = Y and U F = Z exactly when D Y = 0, U Z = 0, and U Y + D Z = 0. The explicit right inverse on these compatible data is v1 Y + h0(Z - U(v1 Y)). The residual is closed under both boundaries; its h0 contraction has lower boundary zero and upper boundary equal to that residual. The indexing includes k=0 and empty ranks above nine, without identifying a negative degree with degree zero.

**Theorem 1.2 (Unique coordinates for every simultaneous quartet solution).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams.affine_fiber_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams.affine_fiber_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For compatible degree-three Y and degree-five Z, every rank-four solution is uniquely lift(Y,Z) + homogeneous(x). Here homogeneous is the existing 35-coordinate quartet chart U D v1 seed, and x is chart(F - lift(Y,Z)). Thus the coordinates describe the entire affine fiber and read the displacement's quartets containing axis 0 and omitting axis 1.

Apply this parametrization to exact forced-vacancy filters in Q9: for each quartet q forced vacant, impose lift(Y,Z)(q) + homogeneous(x)(q) = 0. These are exact affine equations over ZMod 3. A requirement of a vacant facet in every quintet remains the disjunction over its five actual quartet facets; it does not prescribe one facet in advance. Integer boundary, ternary-lift, and remaining support requirements must still be checked for the original Q9 problem. Source registration: https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7643332580

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams.affine_fiber_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9CompatibleSeams.exists_boundary_iff`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9Mod3QuartetChart](Q9Mod3QuartetChart.md)
