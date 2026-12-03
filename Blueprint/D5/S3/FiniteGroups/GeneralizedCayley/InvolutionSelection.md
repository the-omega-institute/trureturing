# Involution Selection

## Abstract

Invariant finite selections and cyclic difference classes.

An invariant finite set is a union of fixed points and two-element orbits. In the cyclic model, nonzero offsets reverse by negation, and the offset of order two exists exactly when the number of rows is even.

**Definition 1.1 (Stable).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Stable`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Stable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Membership in the set is preserved in both directions by applying j.

**Theorem 1.2 (even_of_fixed_free).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.even_of_fixed_free`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.even_of_fixed_free` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {X : Type u_1} [Finite X] {j : X → X}, Function.Involutive j → ∀ {S : Set X}, Stable j S → (∀ x ∈ S, j x ≠ x) → S.ncard % 2 = 0

**Theorem 1.3 (invariant_subset_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.invariant_subset_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.invariant_subset_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {X : Type u_1} [Finite X] {j : X → X}, Function.Involutive j → ∀ {S : Set X}, Stable j S → ∀ (k : ℕ), (∃ T ⊆ S, Stable j T ∧ T.ncard = k) ↔ k ≤ S.ncard ∧ (k % 2 = 0 ∨ ∃ x ∈ S, j x = x)

**Definition 1.4 (Offset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Offset`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Offset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subtype of nonzero elements of ZMod n.

**Definition 1.5 (flipOffset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipOffset`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipOffset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Negate the nonzero offset.

**Theorem 1.6 (flipOffset_involutive).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipOffset_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipOffset_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ (n : ℕ), Function.Involutive (flipOffset n)

**Theorem 1.7 (card_offset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.card_offset`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.card_offset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ (n : ℕ) [NeZero n], Nat.card (Offset n) = n - 1

**Theorem 1.8 (offset_fixed_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.offset_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.offset_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ (n : ℕ) [NeZero n], (∃ x, flipOffset n x = x) ↔ n % 2 = 0

**Definition 1.9 (Slot).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Slot`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Slot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A slot consists of a nonzero offset with a label in Fin c, or a diagonal entry in Y.

**Definition 1.10 (flipSlot).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipSlot`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipSlot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Reverse a nonzero offset with its label unchanged, or apply j to a diagonal entry.

**Theorem 1.11 (flipSlot_involutive).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipSlot_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipSlot_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ (n : ℕ) {Y : Type u_1} (c : ℕ) {j : Y → Y}, Function.Involutive j → Function.Involutive (flipSlot n c j)

**Theorem 1.12 (card_slot).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.card_slot`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.card_slot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ (n : ℕ) [NeZero n] {Y : Type u_1} [Finite Y] (c : ℕ), Nat.card (Slot n c Y) = (n - 1) * c + Nat.card Y

**Theorem 1.13 (stable_slots).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.stable_slots`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.stable_slots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ (n : ℕ) [NeZero n] {Y : Type u_1} [Finite Y] (c : ℕ), 0 < c → ∀ {j : Y → Y}, Function.Involutive j → ∀ (b : ℕ), (∃ T, Stable (flipSlot n c j) T ∧ T.ncard = b) ↔ b ≤ (n - 1) * c + Nat.card Y ∧ (b % 2 = 0 ∨ n % 2 = 0 ∨ ∃ y, j y = y)

**Definition 1.14 (finish).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.finish`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.finish` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add the offset to the row label for an off-diagonal slot. A diagonal slot stays at the same row.

**Definition 1.15 (reverseSlot).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.reverseSlot`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.reverseSlot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Move to the endpoint row and reverse the slot.

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Offset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Slot`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.Stable`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.card_offset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.card_slot`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.even_of_fixed_free`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.finish`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipOffset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipOffset_involutive`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipSlot`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.flipSlot_involutive`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.invariant_subset_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.offset_fixed_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.reverseSlot`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.stable_slots`
