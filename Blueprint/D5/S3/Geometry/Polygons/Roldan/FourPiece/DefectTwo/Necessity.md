# Defect two forces a Pell equation

## Abstract

The necessary Pell condition for defect two in four-piece hexagon partitions.

**Theorem 1.1 (The necessary direction of Roldán's defect-two classification).**

$$\forall n \in \mathbb{Z}, p \in (\operatorname{Finset}(\mathrm{Cell}))^{\operatorname{Fin}(4)},\quad(2 \le n \land \operatorname{Partitions}(n, p) \land \operatorname{Noncongruent}(p) \land \Delta(p) = 2) \longrightarrow \exists m, x \in \mathbb{Z}, 0 < m \land 0 < x \land n = 2m \land x^2 - 10m^2 = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity.pell_of_defect_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Érika Roldán (2026). *The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds*. URL: <https://arxiv.org/abs/2612.12915v1>.

*Commentary.*

Here p assigns each unit triangle in the side-n lattice hexagon to one of four nonempty pieces with convex closed realizations. The four pieces are pairwise noncongruent under Euclidean isometries. The defect Δ(p) is measured in unit triangles.

For n ≥ 3 the small-defect cap theorem produces an actual cap after symmetry. At its level k the cap has area (2n − k)² − n². Twice the deviation from the mean 3n²/2 must be one of −3, −2, 2, 3. Deviation 2 gives the positive Pell equation.

The cap complement is partitioned by two lattice chords or by three rays meeting at a Y-junction. For n ≥ 1425 the area and congruence constraints on these forms give the Pell condition. For 3 ≤ n ≤ 1424, a square-root bound reduces the other cap deviations to eight candidate pairs, and exact cut tests settle these cases.

At n = 2 each area is between five and seven. Convex cell pieces are captured by slabs in the three axial coordinates. A finite exact-cover check on the 24 elementary triangles excludes every balanced pairwise noncongruent cover.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity.pell_of_defect_two`
