# A common facet or a common coface

## Abstract

Cliques and facet-disjoint pairs in Johnson graphs

**Theorem 1.1 (A Johnson clique is concentrated around a facet or a coface).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking.johnson_clique_dichotomy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking.johnson_clique_dichotomy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consider a finite family of (k+1)-sets in which any two distinct members meet in k elements. Fix two distinct members A and B. Either every member contains A ∩ B, or every member is contained in A ∪ B.

If some member C misses an element of A ∩ B, the two k-element intersections C ∩ A and C ∩ B together cover C. A member D that contains A ∩ B and extends outside A ∪ B meets A ∪ B precisely in A ∩ B. It would therefore meet C in fewer than k elements, a contradiction.

**Theorem 1.2 (Seven tetrahedra on nine labels contain a facet-disjoint pair).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking.nine_label_tetrahedral_packing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking.nine_label_tetrahedral_packing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a common triangle, each member has precisely one extra label and there are six extra labels. Within a common five-set there are five distinct four-subsets. A family of at least seven distinct four-sets must therefore contain two whose intersection has at most two elements.

In the signed exterior model for Hong–Wu–Xia Problem 2, a tetrahedron meeting three occupied triangles coherently permits a boundary replacement. Two tetrahedra whose intersection has at most two labels alter disjoint triangle sites, so the two replacements commute. This is the pair selection step used when reducing the twenty-face Hodge endpoint to sixteen faces.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking.johnson_clique_dichotomy`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking.nine_label_tetrahedral_packing`
