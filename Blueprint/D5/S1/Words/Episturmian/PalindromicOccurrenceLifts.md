# Palindromic occurrence lifts

## Abstract

Palindromic occurrence lifts

**Definition 1.1 (Occurrence).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.Occurrence`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.Occurrence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite list of letters beginning at the given position and of the pattern length equals the pattern.

**Definition 1.2 (markedStart).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.markedStart`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.markedStart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The start of a source letter is the total length of all elementary images preceding it.

**Definition 1.3 (interiorLift).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interiorLift`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interiorLift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Delete the first and last marker from the boundary lift Hword.

**Theorem 1.4 (boundary_occurrence_map).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.boundary_occurrence_map`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.boundary_occurrence_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every occurrence of Hword starts at the image boundary of an occurrence of the original pattern. The empty source pattern is allowed.

**Theorem 1.5 (interior_palindrome_iff).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_palindrome_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_palindrome_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a word starting with a non-marker, the trimmed lift is palindromic exactly when the source word is palindromic.

**Theorem 1.6 (interior_occurrence_map).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_occurrence_map`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_occurrence_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every occurrence of the trimmed palindrome starts one position after the boundary of an occurrence of its source word. The boundary lies in the same elementary image as the initial non-marker.

**Theorem 1.7 (boundary_strict_prefix).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.boundary_strict_prefix`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.boundary_strict_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The boundary lift preserves proper prefix order and strictly increases lengths between unequal nested inputs.

**Theorem 1.8 (interior_strict_prefix).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_strict_prefix`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_strict_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The interior lift preserves proper prefix order for inputs beginning with the same non-marker.

**Theorem 1.9 (palindrome_occurrence_descent).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.palindrome_occurrence_descent`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.palindrome_occurrence_descent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A palindrome beginning in the marker decodes from a boundary to a palindrome that can be empty. A palindrome beginning in a non-marker decodes from the interior to a nonempty palindrome with that initial letter.

**Definition 1.10 (tailWord).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.tailWord`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.tailWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The standard word of the directive beginning at the given level.

**Definition 1.11 (address).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address`

*Formalization.* `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The boundary of a level image in original-word coordinates.

**Theorem 1.12 (address_occurrence_step).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address_occurrence_step`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address_occurrence_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The boundary and interior lifts carry starts by zero and the first child weight in original-word coordinates, respectively.

**Theorem 1.13 (address_child_at_cut).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address_child_at_cut`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address_child_at_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first child is selected exactly when the parent offset is below its weight. The other branch subtracts that weight and uses the parent letter.

**Theorem 1.14 (extendedMu_boundary_step).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.extendedMu_boundary_step`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.extendedMu_boundary_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extending an elementary boundary lift to the original word adds the next marker image in the prescribed conjugate position.

**Theorem 1.15 (extendedMu_interior_trim).**

Lean statement: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.extendedMu_interior_trim`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.extendedMu_interior_trim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extending a non-marker interior lift trims one first-child image length from each end of the expanded palindrome.

## References

- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.Occurrence`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address_child_at_cut`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.address_occurrence_step`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.boundary_occurrence_map`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.boundary_strict_prefix`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.extendedMu_boundary_step`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.extendedMu_interior_trim`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interiorLift`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_occurrence_map`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_palindrome_iff`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.interior_strict_prefix`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.markedStart`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.palindrome_occurrence_descent`
- Truth anchor: `D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.tailWord`
- Dependency: [D5/S1/Words/Episturmian/BoundedPowers](BoundedPowers.md)
