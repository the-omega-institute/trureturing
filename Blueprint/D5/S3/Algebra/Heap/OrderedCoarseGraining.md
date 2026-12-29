# Ordered products around cells

## Abstract

Replacing a factor inside an ordered product multiplies it on the right by a conjugate, so the change of a path under gluing steps is an ordered product of cells carried back to its first point.

The factors lie in a group that need not be commutative. A product of several factors is taken from left to right, and an inverse is written inv. Equality in the statements is a relation that the group laws make a congruence.

U assigns a group element to each ordered pair of points. A path is a finite list of points, and holonomy(s) is the product of the values of U along the consecutive pairs of the path s, with later pairs on the left. The path with one point has the value one.

A gluing step writes the current path as three consecutive parts and replaces the middle part by another path with the same two ends. Its anchored cell is inv(P) inv(B) C P, where P is the value of the unchanged first part, B that of the replaced part and C that of its replacement.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Replacing the middle factor of a product).**

$$\operatorname{GroupLaws}\left(G\right) \Rightarrow {(\forall P, B, C, D, \operatorname{prod}\left(D, C, P\right) = \operatorname{mul}\left(\operatorname{prod}\left(D, B, P\right), \operatorname{prod}\left(\operatorname{inv}\left(P\right), \operatorname{inv}\left(B\right), C, P\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/OrderedCoarseGraining.replace_middle_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The change from B to C appears as the cell inv(B) C, conjugated by the factor P on its right.

This is Omega.GroupOps.Laws.coarse_grain.

**Theorem 1.2 (The path after a list of gluing steps).**

$$\left(\operatorname{GroupLaws}\left(G\right) \land \operatorname{gluing}\left(s, t, w\right)\right) \Rightarrow \operatorname{holonomy}\left(t\right) = \operatorname{mul}\left(\operatorname{holonomy}\left(s\right), \operatorname{anchoredCells}\left(w\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/OrderedCoarseGraining.holonomy_after_gluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here w is a list of gluing steps that leads from the path s to the path t, and anchoredCells(w) is the ordered product of their anchored cells. The list is given. That a triangulated surface has such a list is not part of the statement.

This is Omega.SimplicialCoboundary.Gluings.holonomy_eq.

**Theorem 1.3 (An anchored cell is a closed path).**

$$\left(\operatorname{GroupLaws}\left(G\right) \land \operatorname{reversible}\left(U\right)\right) \Rightarrow \operatorname{anchoredCell}\left(w\right) = \operatorname{holonomy}\left(\operatorname{lasso}\left(w\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/OrderedCoarseGraining.anchored_cell_eq_loop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reversible means U(b, a) = inv(U(a, b)) for all points. The lasso of a step runs from the first point along the unchanged first part, along the replacement, back along the replaced part and back to the first point.

This is Omega.SimplicialCoboundary.Gluings.anchoredCell_eq_holonomy.

## References

- Truth anchor: `D5/S3/Algebra/Heap/OrderedCoarseGraining.anchored_cell_eq_loop`
- Truth anchor: `D5/S3/Algebra/Heap/OrderedCoarseGraining.holonomy_after_gluing`
- Truth anchor: `D5/S3/Algebra/Heap/OrderedCoarseGraining.replace_middle_factor`
