# Cancellation across opposite square corners

## Abstract

Four aligned neighbours in the signed nine-cube

Hong, Wu and Xia ask whether the nine-cube contains 258 points inducing maximum degree three. In the seven-active-axis contact problem, four endpoint labels can align at an exterior row. https://arxiv.org/html/2610.09483v1#Thmproblem2

**Theorem 1.1 (A two-term exterior row aligns the other corner).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.terms_eq_of_twoTermExterior`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.terms_eq_of_twoTermExterior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If an exterior corner sees only the two intermediate vertices of a coordinate square, its row makes their signed contributions cancel. The Huang square has sign product minus one, so the same vertices contribute equally at the opposite corner.

**Theorem 1.2 (Three opposite-corner rows align four contributions).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.four_terms_aligned`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.four_terms_aligned` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply opposite-corner alignment along a path of three pairs of flip directions. A nonzero label at the initial neighbour makes the common term nonzero.

**Theorem 1.3 (Four equal unit terms require eight occupied neighbours).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.eight_le_occupied_of_four_aligned`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.eight_le_occupied_of_four_aligned` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The other terms must cancel a sum of absolute value four. Since each occupied neighbour contributes at most one in absolute value, at least four more neighbours are occupied.

**Theorem 1.4 (A subcubic support excludes the pattern with seven neighbours).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.no_seven_neighbour_pattern`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.no_seven_neighbour_pattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four occupied neighbours place the centre outside the support by the degree bound. Apply the exterior row equation and the eight-neighbour bound.

For the canonical 6-by-8 contact torus, saturation of two opposite endpoints leaves at most seven available neighbours in this row. The coordinate normalization and saturation argument are recorded in the research proof. https://github.com/the-omega-institute/trureturing-requests/issues/1108#issuecomment-7393738803

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.eight_le_occupied_of_four_aligned`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.four_terms_aligned`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.no_seven_neighbour_pattern`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction.terms_eq_of_twoTermExterior`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/BalancedCubeComponentBoundary](../../BalancedCubeComponentBoundary.md)
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang](../Q9IsotropicHuang.md)
