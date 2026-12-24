# Strict decision gain from the physical cap count

## Abstract

Strict decision gain from the physical cap count

**Theorem 1.1 (The two directional distances separate support leakage from Pearson divergence).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.acceptance_weighted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.acceptance_weighted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For event probability alpha and observed count marginals p and q, the physical-weighted distance is 1 minus alpha minus the physical mass on empty event fibres. The collision-free weighted distance is 1 minus alpha minus alpha times the Pearson chi-square divergence of q relative to p. The equalities use actual uniform conditional rows and their zero-weight fallback.

**Theorem 1.2 (Every admissible shortfall of at least two has a physical cap count beyond the collision-free ceiling).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.physical_tail_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.physical_tail_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one mark-three site, the remaining mark-two sites, and the original cap flags. The protected two-cap gluing identity gives the exact shortfall while one fewer noncap site creates support leakage.

**Theorem 1.3 (Literal cap-count observation strictly improves blind minimax reconstruction).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.literal_minimax_strict_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.literal_minimax_strict_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact physical tail and the support/chi-square formulas construct a normalized legal common decoder with maximal error strictly below half the total variation of the original full uniform word laws. No asymptotic approximation or independent sampler assertion is required.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.acceptance_weighted`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.literal_minimax_strict_gain`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.physical_tail_nonempty`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax](LiteralCollisionCountMinimax.md)
