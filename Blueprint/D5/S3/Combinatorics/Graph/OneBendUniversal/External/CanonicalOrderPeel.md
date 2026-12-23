# Peeling a chordless outer vertex

## Abstract

Assume a finite two-connected near-triangulation of order at least four, an outer orbit enumerated by a period m at least three, distinct first vertices and exact coverage of the outer face. Remove a chordless outer vertex w different from both distinguished dart endpoints. Lift the original distinguished dart into the induced complementary graph, retaining both endpoints. The complementary graph is two-connected and every nonouter facial orbit still has third power fixing its darts. There is a period m-prime at least three for the new outer orbit, with injective first vertices and exact coverage of that orbit, and positions p less than q less than m-prime. Taking the first p+1 entries of the new upper contour, inserting w, and appending the new contour from position q gives the old upper contour. A remaining vertex is adjacent to w exactly when it occurs at some position from p through q inclusive.

**Theorem 1.1 (Peeling a chordless outer vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOrderPeel.peel_chordless_outer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOrderPeel.peel_chordless_outer` (`✓ std3`). ∎

*Citation.* David Eppstein, Michael T. Goodrich, Abraham M. Illickan (2024). *Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves with Bounded Curvature*. URL: <https://arxiv.org/abs/2410.12083>.

*Commentary.*

Assume a finite two-connected near-triangulation of order at least four, an outer orbit enumerated by a period m at least three, distinct first vertices and exact coverage of the outer face. Remove a chordless outer vertex w different from both distinguished dart endpoints. Lift the original distinguished dart into the induced complementary graph, retaining both endpoints. The complementary graph is two-connected and every nonouter facial orbit still has third power fixing its darts. There is a period m-prime at least three for the new outer orbit, with injective first vertices and exact coverage of that orbit, and positions p less than q less than m-prime. Taking the first p+1 entries of the new upper contour, inserting w, and appending the new contour from position q gives the old upper contour. A remaining vertex is adjacent to w exactly when it occurs at some position from p through q inclusive.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOrderPeel.peel_chordless_outer`
- Dependency: [D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOuter](CanonicalOuter.md)
