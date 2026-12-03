# Double Coset Rows

## Abstract

Right cosets and intersection sizes in double cosets.

The quotient by the right-coset relation indexes the rows of a double coset. Intersections with the companion left cosets have a uniform cardinality.

**Definition 1.1 (CosetIndex).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.CosetIndex`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.CosetIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient of the group by the right-coset relation of H.

**Definition 1.2 (cosetIndex).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.cosetIndex`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.cosetIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient class of the given group element.

**Definition 1.3 (Rows).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.Rows`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.Rows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The image of the specified subset in the right-coset quotient.

**Definition 1.4 (rowIndex).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.rowIndex`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.rowIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The right-coset class of a member of the specified subset, as an element of the image.

**Theorem 1.5 (rowIndex_surj).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.rowIndex_surj`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.rowIndex_surj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] (H : Subgroup G) (D : Set G), Function.Surjective (rowIndex H D)

**Theorem 1.6 (cosetIndex_eq_iff).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.cosetIndex_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.cosetIndex_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} (x y : G), cosetIndex H y = cosetIndex H x ↔ y ∈ rightCoset H x

**Theorem 1.7 (coset_in_double).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.coset_in_double`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.coset_in_double` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} {x y : G}, y ∈ D H x → rightCoset H y ⊆ D H x

**Theorem 1.8 (double_outside).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.double_outside`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.double_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} {x : G}, x ∉ H → D H x ⊆ (↑H)ᶜ

**Theorem 1.9 (iota_in_double).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.iota_in_double`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.iota_in_double` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x y : G}, y ∈ D H x → iota α y ∈ D H (iota α x)

**Theorem 1.10 (no_forbidden_in_paired).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.no_forbidden_in_paired`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.no_forbidden_in_paired` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) ≠ D H x → Disjoint (D H x) (omega α)

**Theorem 1.11 (offdiag_cell_card).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.offdiag_cell_card`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.offdiag_cell_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x r s : G), r ∈ D H x → s ∈ D H (iota α x) → cosetIndex H r ≠ cosetIndex H s → ((rightCoset H r ∩ iota α '' rightCoset H s) \ omega α).ncard = (rightCoset H x ∩ leftCoset H x).ncard

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.CosetIndex`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.Rows`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.cosetIndex`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.cosetIndex_eq_iff`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.coset_in_double`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.double_outside`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.iota_in_double`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.no_forbidden_in_paired`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.offdiag_cell_card`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.rowIndex`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.rowIndex_surj`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/PairedBlock](PairedBlock.md)
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction](RegularityReduction.md)
