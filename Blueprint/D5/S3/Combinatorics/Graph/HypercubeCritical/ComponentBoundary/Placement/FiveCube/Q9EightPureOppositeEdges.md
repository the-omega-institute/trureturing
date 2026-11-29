# Opposite-colour edges among eight pure fibres

## Abstract

The transverse joint budget excludes two disjoint opposite-colour pure edges.

In Hong, Wu and Xia's Problem 2, consider the 258-vertex candidate in the five-axis contact geometry. Cubic regularity puts 129 vertices in each parity. Weighting the chosen parity twice and the other parity once gives a total of 387. https://arxiv.org/html/2610.09483v1#Thmproblem2

**Theorem 1.1 (Opposite-colour edges in eight pure fibres must meet).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.no_disjoint_edges_of_geometry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.no_disjoint_edges_of_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A subcubic five-axis fibre with fifteen or more chosen vertices has no opposite-parity vertices. Any opposite vertex would have at least four neighbours in the chosen bank. If a pure interior has all sixteen chosen vertices, cubicity sends forty-eight transverse edges into the opposite banks of its four pure neighbours. The receiving capacity bounds the global joint sum by 384, so each pure interior contributes at most thirty.

The two inactive coordinates act by a double flip. The chosen banks across an opposite-colour edge occupy disjoint collections of its two-point orbits and use at most sixteen slots in total. Each such edge contributes at most fifty to the joint sum. Two disjoint edges, the other four pure fibres, and eight mixed fibres together contribute at most 386.

**Theorem 1.2 (An opposite-colour pure edge uses at most fifteen chosen slots).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.opposite_edge_chosen_le_fifteen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.opposite_edge_chosen_le_fifteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Filling sixteen chosen slots would assign each inactive double-flip orbit to exactly one endpoint. The resulting two-colouring of the residual three-cube uses both colours. At a residual point of same-colour degree d, the owning endpoint contributes at most one opposite point when d is at most one. The degree bound excludes larger d, and the absence of four-cycles excludes simultaneous occupation of both opposite corners. At the other endpoint, separation allows opposite points only when all three residual neighbours have the same owner.

The sum of these capacities over the three-cube is at most ten, as verified in Lean over all nonconstant colourings. The saturated edge would contribute at most forty-two to the joint sum. The six remaining pure fibres and eight mixed fibres contribute at most 344, giving 386 against 387.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.no_disjoint_edges_of_geometry`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.opposite_edge_chosen_le_fifteen`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/BalancedCubeGirth](../../../BalancedCubeGirth.md)
