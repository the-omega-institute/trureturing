# The exact three-piece defect of a lattice hexagon

## Abstract

The attained minimum area defect of a three-piece triangular-lattice hexagon partition.

**Theorem 1.1 (Roldán's Conjecture 6.3).**

$$\begin{aligned}\left(D_{3}\right)\left(n\right) = \operatorname{II}\left(x_{-}\right), n = 2, 3\\\left(D_{3}\right)\left(n\right) = \operatorname{min}\left(\operatorname{II}\left(x_{-}\right), \operatorname{II}\left(x_{+}\right), \operatorname{I}\left(x_{-}, x_{+}\right)\right), n \ge 4\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/Roldan/Main.roldan_three_piece_defect_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/roldan-2026-taeuber-arp-conjecture-63` (proved) by `D5/S3/Geometry/Polygons/Roldan/Main.roldan_three_piece_defect_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"roldan-2026-taeuber-arp-conjecture-63","declaration_gid":"D5/S3/Geometry/Polygons/Roldan/Main.roldan_three_piece_defect_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Érika Roldán (2026). *The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds*. URL: <https://arxiv.org/abs/2612.12915v1>.

*Commentary.*

For each integer n ≥ 2, D₃(n) is the minimum of the largest piece area minus the smallest over partitions of the side-n regular triangular-lattice hexagon into exactly three nonempty, pairwise noncongruent convex polyiamonds. Each elementary triangle contributes one unit of area. The three pieces are disjoint on cells and may share boundary points. The axial coordinates recover Euclidean distances, so congruence includes all plane isometries, including reflections and isometries that do not preserve the lattice.

In the source formula, x₋ is the floor of n√3 and x₊ = x₋ + 1. II(x) minimizes the defect over second cuts in the T-partition family for a fixed chord of length x, ignoring congruence in that definition. I(x,y) is the spread of the full-chord area triple (x² − n², y² − n², 8n² − x² − y²). At n = 2 and n = 3, x₊ = 2n, so the source omits both II(x₊) and I(x₋,x₊). The minima there are 6 and 8, respectively.

The proof derives the two-chord or Y cut alternatives from an arbitrary admissible partition and compares its defect with the displayed value. Best second cuts give admissible T witnesses, and opposite parallel cuts give the full-chord witness for n ≥ 4. The Lean IsLeast conclusion gives both a partition attaining the displayed value and a lower bound for every admissible partition, in elementary-triangle units.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/Roldan/Main.roldan_three_piece_defect_minimum`
