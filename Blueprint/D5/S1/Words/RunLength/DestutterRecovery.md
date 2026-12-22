# Recovery from destuttering and prefix run indices

## Abstract

A run index decodes each letter, and all interior indices are needed for uniform recovery.

**Definition 1.1 (Prefix run index).**

Lean statement: `D5/S1/Words/RunLength/DestutterRecovery.prefixChanges`

*Formalization.* `D5/S1/Words/RunLength/DestutterRecovery.prefixChanges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given decidable equality, take the prefix through the supplied zero-based position, collapse each constant run by List.destutter with disequality, and subtract one in the natural numbers from the resulting length.

**Theorem 1.2 (Recover a letter by its prefix run index).**

Lean statement: `D5/S1/Words/RunLength/DestutterRecovery.getElemOpt_destutter_prefixChanges`

*Proof.* Machine-checked in Lean as `D5/S1/Words/RunLength/DestutterRecovery.getElemOpt_destutter_prefixChanges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every valid position in a finite list over a type with decidable equality, the optional lookup in its fully destuttered list at the prefix run index equals the optional lookup at the original position.

The recursion on the source list either absorbs an equal neighbor or adds one letter to the compressed prefix and the compressed list. The selected letter stays synchronized in both branches.

**Theorem 1.3 (Sharp sampling condition).**

Lean statement: `D5/S1/Words/RunLength/DestutterRecovery.sampled_recovery_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Words/RunLength/DestutterRecovery.sampled_recovery_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a length and a set of valid positions in words of that length, over a type with decidable equality and two distinct elements. Equality of the compressed lists and equality of the sampled prefix run indices force equality of the original lists exactly when every interior position is sampled.

The initial run index is zero, and the final run index follows from the compressed length. When an interior index is absent, shift a single change between two distinct letters by one position. Both compressed lists agree, and their prefix run indices differ only at the absent position.

## References

- Truth anchor: `D5/S1/Words/RunLength/DestutterRecovery.getElemOpt_destutter_prefixChanges`
- Truth anchor: `D5/S1/Words/RunLength/DestutterRecovery.prefixChanges`
- Truth anchor: `D5/S1/Words/RunLength/DestutterRecovery.sampled_recovery_iff`
