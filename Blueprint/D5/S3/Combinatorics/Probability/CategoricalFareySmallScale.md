# Exact small determinant scale lower certificates

## Abstract

CategoricalFareySmallScale

A finite collection of 613 checked gap blocks supplies the scale lower bounds for determinant caps four through thirty-five. Each block is either an interval forbidden by a consecutive denomination pair, or a singleton forbidden by a general coprime residue witness. The determinant-six scale ten is deliberately left to the actual geometric slice proof. No assertion of scale sufficiency or full universal scale classification is made here.

**Theorem 1.1 (Coprime residue obstruction).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.coprime_coin_residue_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.coprime_coin_residue_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A residue coefficient less than the modulus is the least possible nonnegative coefficient in that class. Coprime modular cancellation therefore obstructs every nonnegative representation if that coefficient's coin weight already exceeds the scale.

**Theorem 1.2 (Sound mixed gap cover).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.smallCover_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.smallCover_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induct on the actual checked intervals, each one ruling out every scale through its endpoint by the consecutive or coprime residue test. The terminal coverage condition excludes all integers below the target.

**Theorem 1.3 (Small determinant exact lower scale bounds).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.small_farey_scale_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.small_farey_scale_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each cap from four through thirty-five the concrete gap list is verified by ordinary kernel reduction. Every positive FareyPairScale is at least the stated threshold, or is the explicit determinant-six scale ten candidate.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.coprime_coin_residue_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.smallCover_sound`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.small_farey_scale_lower`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge](CategoricalFareyFiniteScaleBridge.md)
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyTerminalConductor](CategoricalFareyTerminalConductor.md)
