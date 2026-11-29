# Ordered mass and clique number

## Abstract

The ordered adjacent mass of a finite graph is bounded by the Motzkin–Straus coefficient determined by its clique number.

**Theorem 1.1 (Motzkin–Straus bound for arbitrary nonnegative weights).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight.orderedAdjWeight_le_clique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight.orderedAdjWeight_le_clique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the total mass is zero, every weight vanishes. Otherwise divide each vertex mass by the positive total, obtaining a probability simplex point.

Transfer mass to a clique without decreasing the ordered adjacent weight. Cauchy–Schwarz bounds the sum of squared masses on that clique below by the reciprocal of the clique number. Subtract the diagonal contribution from the total ordered mass and rescale by the square of the original total.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight.orderedAdjWeight_le_clique`
