# Private colors on residual edges

## Abstract

Alternating along the even paths of each cut residual factor gives two private colors.

**Definition 1.1 (Uncut factor edges).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.uncutEdges`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.uncutEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The support is the native residual factor edge set with its selected matching removed.

**Definition 1.2 (Endpoints missing a private color).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.privateOmitted`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.privateOmitted` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A cut of this factor omits true at its source and false at its target.

**Theorem 1.3 (Exact private color support).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.residual_private_colors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.residual_private_colors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every vertex each private color occurs at most once. A color is absent exactly at the corresponding endpoint of a cut in this factor. The ordinary and half-offset cases both include the cyclic wrap.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.privateOmitted`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.residual_private_colors`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors.uncutEdges`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts](SelectedRowCuts.md)
