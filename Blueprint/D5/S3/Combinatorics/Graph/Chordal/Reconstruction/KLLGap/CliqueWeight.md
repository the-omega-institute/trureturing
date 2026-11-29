# Ordered mass and clique number

## Abstract

The ordered adjacent mass of a finite graph is bounded by the Motzkin–Straus coefficient determined by its clique number.

**Theorem 1.1 (Motzkin–Straus bound for arbitrary nonnegative weights).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight.orderedAdjWeight_le_clique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight.orderedAdjWeight_le_clique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the total mass is zero, every weight vanishes. Otherwise divide each vertex mass by the positive total, obtaining a probability simplex point.

Diagonal terms and the ordered edges of the complementary graph partition all ordered pairs together with the original edges. Apply the frozen unpenalized simplex minimum on the complementary graph. Its independence number is the original graph's clique number. Rescale the inequality by the square of the total mass.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/CliqueWeight.orderedAdjWeight_le_clique`
- Dependency: [D5/S3/Quantum/Semigroups/WuQuarticGraph](../../../../../Quantum/Semigroups/WuQuarticGraph.md)
