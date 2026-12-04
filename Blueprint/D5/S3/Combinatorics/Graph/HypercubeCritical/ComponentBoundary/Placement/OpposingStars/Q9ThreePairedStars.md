# Three paired stars obstruct a cubic shore

## Abstract

The two normalized placements of three opposing Huang stars have no cubic completion.

In Hong, Wu and Xia's nine-cube problem, mask row 2370 has three four-coordinate cliques. The local star argument assigns an opposing pair of centres to each clique. Coordinate permutations and exchange of the shores reduce the relative placements to two representatives. https://github.com/the-omega-institute/trureturing-requests/issues/1108#issuecomment-7400399772

**Theorem 1.1 (Neither normalized placement has a cubic shore).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9ThreePairedStars.no_three_paired_stars`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9ThreePairedStars.no_three_paired_stars` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix one representative and the twelve core leaves on the opposite shore. Separation and the prescribed distance-two masks rule out some vertices on the first shore. Cubicity at occupied vertices and even neighbour counts at exterior vertices give its remaining clauses.

Each clause follows from the normalized cube hypotheses. The two LRAT derivations are checked in Lean. The theorem takes the normalized placement as a hypothesis.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9ThreePairedStars.no_three_paired_stars`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9SharedContactGeometryReplay](../Q9SharedContactGeometryReplay.md)
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9TightDistanceTwoCNF](../Q9TightDistanceTwoCNF.md)
