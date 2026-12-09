# Rank-bounded Gram factors characterize the physical tables

## Abstract

Rank-bounded Gram factors characterize the physical tables

**Theorem 1.1 (Rank-bounded Gram factors characterize the physical tables).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading.attainable_iff_rank_bounded_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading.attainable_iff_rank_bounded_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Splitting a square-root factor gives Gram matrices with the child rank bound. Stacking rectangular factors and normalizing by the trace gives the converse. The common Gram size is the product of the parent and child sizes.

**Theorem 1.2 (Orthogonal direct sums mix two tables).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading.mix_density_tables`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading.mix_density_tables` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scaling each Gram by the square root of its mixture weight gives the desired mixture. The two child dimensions add.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading.attainable_iff_rank_bounded_gram`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading.mix_density_tables`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/GramFactors](GramFactors.md)
