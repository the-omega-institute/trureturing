# Four pieces cannot have defect one

## Abstract

The defect-one exclusion for four-piece triangular-lattice hexagon partitions.

**Theorem 1.1 (The defect-one clause of Roldán's four-piece question).**

$$\operatorname{max}_{i}a_{i} - \operatorname{min}_{i}a_{i} \neq 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one` (`✓ std3`). ∎

*Resolves.* `Problems/roldan-2026-taeuber-arp-four-piece-defect-one` (proved) by `D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"roldan-2026-taeuber-arp-four-piece-defect-one","declaration_gid":"D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Érika Roldán (2026). *The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds*. URL: <https://arxiv.org/abs/2612.12915v1>.

*Commentary.*

For every positive integer n, take a side-n regular hexagon tiled by elementary lattice triangles. An admissible partition assigns each triangle to exactly one of four nonempty pieces. The union of the closed triangles in each piece is convex, and the four pieces are pairwise noncongruent under Euclidean plane isometries, including reflections. In the formula, aᵢ is the number of elementary triangles in piece i.

The four areas sum to 6n². For even n the total is divisible by four, which rules out four integer areas taking both of two consecutive values. At n = 1 an admissible partition would contain two congruent unit triangles. For odd n ≥ 3, defect one forces two pieces at each of the neighboring areas (3n² − 1)/2 and (3n² + 1)/2.

The full-chord case uses the chord-cap area x² − n² and the residues of 2x² modulo five. For a central chord with transverse cuts on both sides, near equality of area would force congruent parallelograms. Without a full chord, total turn and incidence counts force either two interior junctions joined by one edge or three interior junctions joined in a triangle. The actual cells yield the two-Y or Y-and-T regions in the first case and a pinwheel in the second. The area and congruence constraints exclude defect one in each form.

This settles the defect-one clause of Section 10, question (2). The characterization of the side lengths attaining defect two is a separate question.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/Roldan/FourPiece/Main.no_four_piece_defect_one`
