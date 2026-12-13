# Four pieces cannot have defect one

## Abstract

The defect-one exclusion for four-piece triangular-lattice hexagon partitions.

**Theorem 1.1 (The defect-one clause of Roldán's four-piece question).**

$$\forall n \in \mathbb{Z},\quad p \in (\operatorname{Finset}(\mathrm{Cell}))^{\operatorname{Fin}(4)},\quad (0 < n \land \operatorname{Partitions}(n, p) \land \operatorname{Noncongruent}(p)) \longrightarrow \operatorname{max}_{i}a_{i} - \operatorname{min}_{i}a_{i} \neq 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one` (`✓ std3`). ∎

*Resolves.* `Problems/roldan-2026-taeuber-arp-four-piece-defect-one` (proved) by `D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"roldan-2026-taeuber-arp-four-piece-defect-one","declaration_gid":"D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Érika Roldán (2026). *The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds*. URL: <https://arxiv.org/abs/2612.12915v1>.

*Commentary.*

For every positive integer n, take a side-n regular hexagon tiled by elementary lattice triangles. An admissible partition assigns each triangle to exactly one of four nonempty pieces. The union of the closed triangles in each piece is convex, and the four pieces are pairwise noncongruent under Euclidean plane isometries, including reflections. In the formula, Partitions(n,p) imposes the cell partition and convexity conditions, Noncongruent(p) imposes the pairwise isometry condition, and aᵢ counts the cells in piece i.

The four areas sum to 6n². For even n the total is divisible by four, which rules out four integer areas taking both of two consecutive values. At n = 1 an admissible partition would contain two congruent unit triangles. For odd n ≥ 3, defect one forces two pieces at each of the neighboring areas (3n² − 1)/2 and (3n² + 1)/2.

For odd n ≥ 3, assume defect one and a full interior lattice chord, each point of which belongs to two distinct pieces. By lattice symmetry the chord lies on y = k with 0 ≤ k < n. The pieces on each side cover that side. A single upper piece would be a cap of area x² − n² with x = 2n − k, excluded by the residues of 2x² modulo five. A single lower piece would have area at least 3n², above either allowed area. Thus each side contains two pieces. The upper pair needs total area at least 3n² − 1, and the cap area forces k = 0.

The two nonempty, cell-disjoint convex pieces covering the closed upper half are the regions on either side of a lattice line. A parallel cut gives another forbidden upper cap. After reflection if needed, a transverse cut lies on x = t with −n < t < n. For t ≤ 0 the lower-x piece is a parallelogram of area 2n(n + t), but defect one excludes areas divisible by n. For t > 0 the upper-x piece is a triangle of area (n − t)² ≤ n², but defect one requires each piece to have area greater than n². The chord contradiction uses the partition and area premises alone.

Without a full chord, total turn and incidence counts force either two interior junctions joined by one edge or three interior junctions joined in a triangle. The actual cells yield the two-Y or Y-and-T regions in the first case and a pinwheel in the second. The area and congruence constraints exclude defect one in each form.

This settles the defect-one clause of Section 10, question (2). The characterization of the side lengths attaining defect two is a separate question.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one`
