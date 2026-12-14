# The four-piece defect-two classification

## Abstract

The positive Pell sides are exactly the sides admitting a four-piece partition of defect two.

**Theorem 1.1 (Classification by the positive Pell equation).**

$$\forall n \in \mathbb{Z}, 2 \le n \longrightarrow ((\exists p \in (\operatorname{Finset}(\mathrm{Cell}))^{\operatorname{Fin}(4)}, \operatorname{Partitions}(n, p) \land \operatorname{Noncongruent}(p) \land \Delta(p) = 2) \Leftrightarrow (\exists m, x \in \mathbb{Z}, 0 < m \land 0 < x \land n = 2m \land x^2 - 10m^2 = 1))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction.exists_partition_defect_two_iff_pell` (`✓ std3`). ∎

*Resolves.* `Problems/roldan-2026-taeuber-arp-four-piece-defect-two` (proved) by `D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction.exists_partition_defect_two_iff_pell`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"roldan-2026-taeuber-arp-four-piece-defect-two","declaration_gid":"D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction.exists_partition_defect_two_iff_pell","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Érika Roldán (2026). *The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds*. URL: <https://arxiv.org/abs/2612.12915v1>.

*Commentary.*

For an integer side n ≥ 2, an admissible partition p assigns each unit triangle to one of four nonempty pieces with convex closed realizations. Pairwise noncongruence is with respect to Euclidean isometries. The defect Δ(p) is the largest minus the smallest area in elementary triangles.

The necessary condition follows from the cap, complement and side-two analyses. For sufficiency, let n = 2m for a positive Pell solution (m,x). The square residues modulo eight give 4 ∣ n, and the equation gives n < x < 2n. Set k = 2n − x and q = n/4.

In the hexagon with axial coordinates u,v, cut at u = −k and u = 0, and split the half u ≥ 0 at v = −q. These integer cuts partition the cells, and the four boxes have nonempty interiors and convex realizations. The cap, strip, parallelogram and fourth region have areas 3n²/2 + 1, 3n²/2 − 1, 3n²/2 and 3n²/2 respectively.

Their squared diameters in the same order are x², 4n², 37n²/16 and 25n²/16. For the cap, strip and fourth region, the square of the largest axial width bounds the squared distance, and an axial edge attains the maximum. The parallelogram attains its maximum on the diagonal with same-sign axial displacements. The Pell equation makes the four squared diameters distinct.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction.exists_partition_defect_two_iff_pell`
- Dependency: [D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity](Necessity.md)
