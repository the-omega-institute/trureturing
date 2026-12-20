# A direct Schröder bijection for kissing-number grades

## Abstract

Two marked copies of the nonempty packing paths at every positive kissing grade correspond to pairs of native large Schröder paths.

**Definition 1.1 (GeometricPacking).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.GeometricPacking`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.GeometricPacking` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

A member is a nonempty word in the six translated arc types, starting at the origin and finishing on the axis. Its grade is the number of distinct eligible real disk centres. The width is unrestricted.

**Definition 1.2 (geometricPackingEquiv).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPackingEquiv`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPackingEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The identity on arc words changes the geometric kissing count to the equal finite trace grade.

**Definition 1.3 (geometricPackingPathsEquiv).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPackingPathsEquiv`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPackingPathsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

For n > 0, the source is a Boolean mark and a geometric packing path of grade n. The target indexes its two ordered native paths by a split i ≤ n, with semilengths i and n−i. Both inverses are checked.

**Theorem 1.4 (geometricPacking grade pos).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPacking_grade_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPacking_grade_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Every nonempty geometric packing path has at least one kissing disk. The empty pair of native Schröder paths is present at total grade zero.

**Theorem 1.5 (result).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.result` (`✓ std3`). ∎

*Resolves.* `Problems/baril-ramirez-hexagonal-packing-schroder` (proved) by `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"baril-ramirez-hexagonal-packing-schroder","declaration_gid":"D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

The explicit equivalence gives the direct interpretation asked for after Corollary 11 in both editions. The initial-up first-return decomposition packages an ordered pair as a Schröder path of semilength n+1. Removing an initial horizontal step accounts for the complementary rₙ paths.

## References

- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.GeometricPacking`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPackingEquiv`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPackingPathsEquiv`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.geometricPacking_grade_pos`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez.result`
- Dependency: [D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry](ContactGeometry.md)
