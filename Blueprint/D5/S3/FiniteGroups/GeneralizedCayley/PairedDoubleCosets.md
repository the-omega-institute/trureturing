# Paired Double Cosets

## Abstract

Uniform selections in paired distinct double cosets.

Two distinct double cosets exchanged by the involution have no forbidden points. Cyclic labels on the two row sets give uniform selections up to the full capacity of a row.

**Definition 1.1 (cosetEquiv).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.cosetEquiv`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.cosetEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Right multiplication by x bijects H with Hx.

**Definition 1.2 (rowToH).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.rowToH`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.rowToH` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose a representative of the given row and use right multiplication to identify its coset with H.

**Theorem 1.3 (card_double).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.card_double`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.card_double` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {H : Subgroup G} (x : G), Nat.card ↑(D H x) = Nat.card ↑(Rows H (D H x)) * Nat.card ↥H

**Theorem 1.4 (doubleEquiv).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.doubleEquiv`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.doubleEquiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), Nonempty (↑(D H x) ≃ ↑(D H (iota α x)))

**Theorem 1.5 (select_paired_cosets).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.select_paired_cosets`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.select_paired_cosets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) ≠ D H x → ∀ b ≤ (rightCoset H x \ omega α).ncard, RowSelection H (iota α) (D H x ∪ D H (iota α x)) (D H x ∪ D H (iota α x)) b

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.card_double`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.cosetEquiv`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.doubleEquiv`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.rowToH`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.select_paired_cosets`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset](StableDoubleCoset.md)
