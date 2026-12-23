# Stable Double Coset

## Abstract

Uniform selections in involution-stable double cosets.

On an involution-stable double coset, the admissible diagonal cells have equivalent involutions. The odd-size condition is an even number of rows or an admissible fixed point.

**Definition 1.1 (RowSelection).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.RowSelection`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.RowSelection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose an invariant subset of A with exactly b entries in each right coset meeting D.

**Definition 1.2 (restrictInvol).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.restrictInvol`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.restrictInvol` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the ambient map on the subtype of a stable set.

**Theorem 1.3 (restrictInvol_involutive).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.restrictInvol_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.restrictInvol_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} {j : G → G}, Function.Involutive j → ∀ {A : Set G} (hs : Stable j A), Function.Involutive (restrictInvol j hs)

**Theorem 1.4 (stable_double_admissible).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.stable_double_admissible`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.stable_double_admissible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) = D H x → Stable (iota α) (D H x \ omega α)

**Theorem 1.5 (rowIndex_mem_coset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.rowIndex_mem_coset`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.rowIndex_mem_coset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} {D A : Set G} (hAD : A ⊆ D) (a : ↑A) (x : ↑D), rowIndex H D ⟨↑a, ⋯⟩ = rowIndex H D x ↔ ↑a ∈ rightCoset H ↑x

**Definition 1.6 (stable_cell_equiv).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.stable_cell_equiv`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.stable_cell_equiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let j be an involution on G preserving a subset A of D, and let x and y lie in D. The cell is indexed by the row of a point and the row of its image. It is equivalent to the intersection of A with Hx and the image of Hy under j. The stable double-coset application takes j to be iota and A to be the admissible points.

**Theorem 1.7 (select_stable_coset).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.select_stable_coset`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.select_stable_coset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) = D H x → ∀ (b : ℕ), b ≤ (rightCoset H x \ omega α).ncard → (b % 2 = 0 ∨ Nat.card ↑(Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α) → RowSelection H (iota α) (D H x) (D H x \ omega α) b

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.RowSelection`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.restrictInvol`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.restrictInvol_involutive`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.rowIndex_mem_coset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.select_stable_coset`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.stable_cell_equiv`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.stable_double_admissible`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows](DoubleCosetRows.md)
