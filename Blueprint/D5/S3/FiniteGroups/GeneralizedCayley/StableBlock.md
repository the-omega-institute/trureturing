# Stable Block

## Abstract

Uniform selections in a block with an involution.

Label each off-diagonal cell using its cyclic difference and a finite index. Choose the label for the reversed cell by transport under the involution. Diagonal cells carry their own involution.

**Definition 1.1 (Cell).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.Cell`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.Cell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The elements in row x whose images under j lie in row y.

**Definition 1.2 (reverseCell).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.reverseCell`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.reverseCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An involution exchanges the cell from x to y with the cell from y to x.

**Definition 1.3 (pairedLabel).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.pairedLabel`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.pairedLabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Label a cell using its chosen enumeration on the ordered side of a row pair and transport that labeling across the involution.

**Theorem 1.4 (pairedLabel_reverse).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.pairedLabel_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.pairedLabel_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {A : Type u_1} {n : ℕ} [NeZero n] {j : A → A} (hj : Function.Involutive j) (row : A → ZMod n) (c : ℕ) (labels : (x y : ZMod n) → x ≠ y → Cell j row x y ≃ Fin c) (x y : ZMod n) (hxy : x ≠ y) (a : Cell j row x y), (pairedLabel hj row c labels y x ⋯) ((reverseCell hj row x y) a) = (pairedLabel hj row c labels x y hxy) a

**Definition 1.5 (slotOf).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.slotOf`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.slotOf` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read an off-diagonal offset and label or the diagonal entry associated with a point.

**Theorem 1.6 (slotOf_flip).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.slotOf_flip`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.slotOf_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {A : Type u_1} {n : ℕ} [NeZero n] {Y : Type u_2} {j : A → A} (hj : Function.Involutive j) (row : A → ZMod n) {k : Y → Y} (c : ℕ) (labels : (x y : ZMod n) → x ≠ y → Cell j row x y ≃ Fin c) (diagonal : (x : ZMod n) → Cell j row x x ≃ Y), (∀ (x : ZMod n) (a : Cell j row x x), (diagonal x) ((reverseCell hj row x x) a) = k ((diagonal x) a)) → ∀ (a : A), slotOf hj row c labels diagonal (j a) = flipSlot n c k (slotOf hj row c labels diagonal a)

**Definition 1.7 (rowEquiv).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.rowEquiv`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.rowEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A row is equivalent to its type of cyclic slots.

**Theorem 1.8 (select_stable_block).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.select_stable_block`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.select_stable_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {A : Type u_1} {n : ℕ} [NeZero n] {Y : Type u_2} [Finite Y] {j : A → A} (hj : Function.Involutive j) (row : A → ZMod n) {k : Y → Y} (c : ℕ) (labels : (x y : ZMod n) → x ≠ y → Cell j row x y ≃ Fin c) (diagonal : (x : ZMod n) → Cell j row x x ≃ Y), 0 < c → (∀ (x : ZMod n) (a : Cell j row x x), (diagonal x) ((reverseCell hj row x x) a) = k ((diagonal x) a)) → Function.Involutive k → ∀ b ≤ (n - 1) * c + Nat.card Y, (b % 2 = 0 ∨ n % 2 = 0 ∨ ∃ y, k y = y) → ∃ S, Stable j S ∧ ∀ (x : ZMod n), (S ∩ {a | row a = x}).ncard = b

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.Cell`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.pairedLabel`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.pairedLabel_reverse`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.reverseCell`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.rowEquiv`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.select_stable_block`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.slotOf`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.slotOf_flip`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection](InvolutionSelection.md)
