# The four-piece chord-defect lower bound

## Abstract

A chord-discrepancy lower bound for four-piece triangular-lattice hexagon partitions.

**Theorem 1.1 (A four-piece analogue of Corollary 5.2).**

$$\forall n \in \mathbb{Z},\quad p \in (\operatorname{Finset}(\mathrm{Cell}))^{\operatorname{Fin}(4)},\quad (2 \le n \land \operatorname{Partitions}(n, p) \land \operatorname{Noncongruent}(p)) \longrightarrow \operatorname{min}(n, \left\lfloor\frac{2\delta_{4}(n) + 2}{3}\right\rfloor) \le \Delta(p)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound.four_piece_defect_lower_bound` (`✓ std3`). ∎

*Resolves.* `Problems/roldan-2026-taeuber-arp-four-piece-defect-bound` (proved) by `D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound.four_piece_defect_lower_bound`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"roldan-2026-taeuber-arp-four-piece-defect-bound","declaration_gid":"D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound.four_piece_defect_lower_bound","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Érika Roldán (2026). *The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds*. URL: <https://arxiv.org/abs/2612.12915v1>.

*Commentary.*

Let n ≥ 2 be an integer. Partition the regular side-n triangular-lattice hexagon into four nonempty pieces, assigning each elementary triangle to exactly one piece. The closed realization of each piece is convex, and distinct pieces are noncongruent under plane isometries, including reflections. In the formula, Partitions(n,p) imposes the cell partition and convexity conditions, and Noncongruent(p) imposes pairwise noncongruence. Area counts elementary triangles, and Δ(p) is the largest area minus the smallest among the pieces of p.

The chord discrepancy δ₄(n) is the minimum of |2x² − 5n²| over integers n < x < 2n. The interval contains n + 1. Lean represents the ceiling of 2δ₄(n)/3 by the integer quotient (2δ₄(n) + 2)/3.

The four areas sum to 6n². Summing the three differences of a fixed area Aᵢ from the other areas gives |4Aᵢ − 6n²| ≤ 3Δ. If Δ < n, this puts every area strictly between n² and 3n².

A partition with Δ < n has a full interior chord. In its absence, the lattice interface counts give two Y-junctions, a Y- and T-junction pair, or a pinwheel. In the two-Y case a nonzero diagonal shift of the two wedge profiles gives an area gap greater than n, and aligned profiles give reflected pieces. The intact Y-and-T wedges have either a gap at least n or a reflection symmetry. In a pinwheel, the central area forces positive offsets and bounds each pair sum by n strictly. Comparing the exterior areas from the smallest offset gives a gap at least 2n for unequal offsets. Equal offsets give congruent exterior pieces by rotation.

Normalize the full chord to y = k with 0 ≤ k < n. A single lower piece would have area at least 3n². A single upper piece is an off-center cap because its area is strictly below 3n². In a two-plus-two split, the upper area is at least 3n² − Δ, which forces k = 0 by the cap area formula. Each half is then split by a lattice line. A transverse cut either leaves a triangle of area at most n² or gives a parallelogram whose area is a multiple of 2n. Two such parallelograms must have equal area and are congruent. A parallel cut in one half therefore gives an off-center cap.

The resulting cap is an actual labelled piece after a hexagon symmetry. Its area is x² − n² with x = 2n − k for the cap level 0 < k < n. The area difference estimate gives 2|2x² − 5n²| ≤ 3Δ and hence 2δ₄(n) ≤ 3Δ. When Δ ≥ n the side length gives the bound directly.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound.four_piece_defect_lower_bound`
