# Palindromic cut addresses

## Abstract

Palindromic cut addresses

**Definition 1.1 (weight).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The length of the image of the current directive letter by the preceding morphisms.

**Theorem 1.2 (weight_unbounded_of_directive_changes).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight_unbounded_of_directive_changes`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight_unbounded_of_directive_changes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every cut has a larger directive-image weight if an adjacent directive change occurs beyond every level.

**Theorem 1.3 (weight_unbounded_of_aperiodic).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight_unbounded_of_aperiodic`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight_unbounded_of_aperiodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive eventual period is excluded. An eventually constant directive would give a constant tail whose image is periodic, so there are arbitrarily late changes and the weights exceed every cut.

**Definition 1.4 (leastLevel).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.leastLevel`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.leastLevel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first directive level whose first image block extends strictly past the cut.

**Theorem 1.5 (leastLevel_le_iff).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.leastLevel_le_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.leastLevel_le_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least level is at most the tested level exactly when the weight at that level exceeds the cut.

**Theorem 1.6 (cut_address_existsUnique).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_address_existsUnique`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_address_existsUnique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every level exactly one half-open image interval contains the cut.

**Definition 1.7 (cutIndex).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The index of the unique block containing the original cut at this directive level.

**Definition 1.8 (cutOffset).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutOffset`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutOffset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The distance from the beginning of that block to the original cut.

**Theorem 1.9 (cutIndex_spec).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex_spec`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original cut belongs to the half-open interval of the selected index.

**Theorem 1.10 (cutIndex_eq_of_bounds).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex_eq_of_bounds`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex_eq_of_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any block whose start and end bound the cut in the half-open convention has the selected index.

**Theorem 1.11 (cut_first_block_iff).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_first_block_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_first_block_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From the least level onward the cut lies in the first block and its offset is the original cut.

**Theorem 1.12 (cutOffset_lt_of_lt_leastLevel).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutOffset_lt_of_lt_leastLevel`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutOffset_lt_of_lt_leastLevel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Before the least level the local offset is strictly below the original cut.

**Definition 1.13 (secondChild).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The child number is zero when the offset is below the first child weight and one otherwise.

**Theorem 1.14 (cut_child).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_child`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_child` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An elementary image interval splits this cut into its child index, residual offset and, for a second child, the associated letter.

**Theorem 1.15 (secondChild_eq_zero_of_leastLevel_le).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild_eq_zero_of_leastLevel_le`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild_eq_zero_of_leastLevel_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every level from the least level onward the cut takes the first child.

**Theorem 1.16 (secondChild_eq_one_before_leastLevel).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild_eq_one_before_leastLevel`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild_eq_one_before_leastLevel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the least level is positive, the step immediately below it takes the second child.

**Definition 1.17 (MarkedLift).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.MarkedLift`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.MarkedLift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The zero child uses the marked boundary lift. The one child uses the interior lift of a word starting in a non-marker.

**Theorem 1.18 (MarkedLift.ne_nil).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.ne_nil`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.ne_nil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both legal lifts produce a nonempty image.

**Definition 1.19 (AddressOccurrence).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.AddressOccurrence`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.AddressOccurrence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An occurrence in the tail at a level whose boundary lies at the given position in the original word.

**Definition 1.20 (LiftPath).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.LiftPath`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.LiftPath` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite sequence of marked lifts at the actual child choices of a fixed cut.

**Definition 1.21 (centralSlice).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The central palindrome with the same number of letters removed from both ends.

**Theorem 1.22 (LiftPath.centralSlice_eq).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_eq`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lifting the empty word along the cut path yields the central slice at the final offset.

**Theorem 1.23 (exists_liftPath_from_empty).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.exists_liftPath_from_empty`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.exists_liftPath_from_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A first-child step lifts the empty word to a palindrome, which can be lifted down the actual cut path.

**Theorem 1.24 (centralSlice_at_first_child).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_at_first_child`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_at_first_child` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A first-child step produces a nonempty palindrome at the cut. With offset r its length is the central length minus twice r, and its complete start set is the level boundaries translated by r. Its least start is r.

**Theorem 1.25 (centralSlice_at_leastLevel_succ).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_at_leastLevel_succ`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_at_leastLevel_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be the least directive level whose weight exceeds the cut. The cut is the least start of the slice from the central word at level k+1. This supplies a nonempty palindrome new at the cut.

**Theorem 1.26 (cut_letter_of_all_subtractions).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_letter_of_all_subtractions`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_letter_of_all_subtractions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every lower step takes the second child, the letter at the cut is the directive letter at the least level.

## References

- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.AddressOccurrence`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.LiftPath`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.MarkedLift`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_at_first_child`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_at_leastLevel_succ`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.centralSlice_eq`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex_eq_of_bounds`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutIndex_spec`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutOffset`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cutOffset_lt_of_lt_leastLevel`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_address_existsUnique`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_child`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_first_block_iff`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.cut_letter_of_all_subtractions`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.exists_liftPath_from_empty`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.leastLevel`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.leastLevel_le_iff`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.ne_nil`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild_eq_one_before_leastLevel`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.secondChild_eq_zero_of_leastLevel_le`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight_unbounded_of_aperiodic`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicCutAddresses.weight_unbounded_of_directive_changes`
- Dependency: [D5/S1/Words/Episturmian/PalindromicOccurrenceLifts](PalindromicOccurrenceLifts.md)
