# Color prediction for ordered distinct pairs

## Abstract

Predict the second color of an ordered pair of distinct positions from a summary of its first color. When some realized color is allowed second, the loss against the exact first color is either zero or the largest allowed second-color multiplicity.

The legal pairs have their first and second colors in their respective allowed sets. Each pair counts equally. A decoder chooses a second color from the observed summary of the first color. The finite factorization optimum gives the sum of the best attainable counts over observed groups.

**Theorem 1.1 (Fixed-guess count).**

Lean statement: `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.hits_constant`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.hits_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an allowed second color, multiply its multiplicity by the number of first positions. When that color is also allowed first, subtract its multiplicity to exclude identical positions. A guess outside the allowed second colors hits no pair.

**Theorem 1.2 (Exact optimum for a summary).**

Lean statement: `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.summary_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.summary_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The optimum is the number of allowed first positions times the largest allowed second-color multiplicity. Subtract that multiplicity exactly when all maximizing colors are allowed first and they all have the same summary. Whenever a decoder exists, the formula includes empty legal sets and gives an attained zero if no allowed second color occurs.

**Theorem 1.3 (Loss relative to the first color).**

Lean statement: `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.hit_loss`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.hit_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When an allowed second color occurs, a summary loses one largest multiplicity precisely when there are at least two maximizing colors, they are all allowed first, and their summaries coincide. In all other cases the full first color and the summary have equal optimal hit counts. A constant summary models prediction without the first color.

## References

- Truth anchor: `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.hit_loss`
- Truth anchor: `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.hits_constant`
- Truth anchor: `D5/S3/ConceptDynamics/TargetRisk/OffDiagonalColorHits.summary_optimum`
- Dependency: [D5/S3/ConceptDynamics/TargetRisk/MaximumFactorCompatibleSubdomain](MaximumFactorCompatibleSubdomain.md)
