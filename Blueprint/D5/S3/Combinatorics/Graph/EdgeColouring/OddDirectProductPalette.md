# An adjacent-distinguishing palette for odd products

## Abstract

Assemble a total coloring from the base factor, the shared matching and the uncut residual factors.

**Theorem 1.1 (Palette for odd column order at least five).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductPalette.avd_odd_product_large`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductPalette.avd_odd_product_large` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 2r+1 rows and odd column order n at least five, the base uses one color per row, the combined cut matching uses one shared color, and each residual factor uses two private colors. The total palette has 2r(n−1)+2 colors. At a vertex on the unmatched row the shared color is absent. Every other vertex is an endpoint of a cut and misses a private color of its factor. Each such omission confines the vertex to one endpoint row, so adjacent vertices have different local color sets.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductPalette.avd_odd_product_large`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/ProductColoring](OddLexCycle/ProductColoring.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors](ResidualPrivateColors.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor](SharedCutColor.md)
