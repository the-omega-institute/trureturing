# The two-dimensional hexagonal lower bound

## Abstract

The real zero-sum subspace of three coordinates with the supremum norm is two-dimensional. Its finite chordal reconstruction lower bounds converge to four thirds.

**Theorem 1.1 (Dimension of the hexagonal plane).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon.finrank_pathHexagon`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon.finrank_pathHexagon` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Projection to the first two coordinates is a linear equivalence from the zero-sum subspace to the real coordinate plane. The inverse appends the negative sum of the first two entries.

**Theorem 1.2 (Strict finite obstruction at every positive tolerance).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon.kll_chordal_dim_two_tight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon.kll_chordal_dim_two_tight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive tolerance choose a finite chordal graph and a skew gain for which every triangle curl has norm at most one. For every potential p, at least one edge xy has residual ‖g(x,y) + p(x) − p(y)‖ above 4/3 minus the tolerance.

The path-power witness with parameter m forces every potential to have an edge residual of norm at least 4m/(3m+4), while all triangle curls have norm at most one. The third power of a finite path is an interval graph and therefore chordal.

Choose m larger than 16 divided by the tolerance. Cross multiplication yields a strict lower bound above four thirds minus the tolerance. The witness space has real dimension two.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon.finrank_pathHexagon`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon.kll_chordal_dim_two_tight`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/ThreeTreeBanachSharpBounds](../../ThreeTreeBanachSharpBounds.md)
