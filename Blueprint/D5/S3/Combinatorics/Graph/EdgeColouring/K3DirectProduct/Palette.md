# The palette threshold in the three-by-three direct product

## Abstract

A six-color witness attains the adjacent-degree lower bound at order three.

**Theorem 1.1 (Lower bound for three rows).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.avd_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.avd_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least three, any adjacent-vertex-distinguishing total coloring of the three-row product uses a palette of size at least 2n. Two adjacent vertices have the same degree 2(n−1).

**Definition 1.2 (Six-color total coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.threeTotal`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.threeTotal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertex uses its row color. If the two coordinates of an edge advance in agreeing cyclic directions, the edge uses the third row's color. If the directions oppose, it uses the third column's color from the disjoint column palette.

**Theorem 1.3 (Color set at each vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.threeTotal_colors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.threeTotal_colors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vertex color and incident edge colors together exhaust the palette except for the vertex's column color.

**Theorem 1.4 (Adjacent distinction).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.avd_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.avd_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjacent vertices differ in column, so their missing colors differ. This construction gives an adjacent-vertex-distinguishing total coloring of the three-by-three product with six colors.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.avd_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.avd_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.threeTotal`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette.threeTotal_colors`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations](Foundations.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate](../OddLexCycle/CycleTemplate.md)
