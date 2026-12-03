# Subgroup Regular Set

## Abstract

Exact classification of regular subgroups in generalized Cayley graphs.

The minimum admissible size of an exterior right coset is the exact exterior bound. When the forbidden set is a subgroup, this minimum equals the piecewise capacity in Theorem 4.7.

**Theorem 1.1 (classification_lmin).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.classification_lmin`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.classification_lmin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. For every pair of natural numbers a and b, H is a regular set of valencies a and b exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the minimum of the sizes of Hx outside W over x outside H.

**Theorem 1.2 (result).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. Assume W is a subgroup. For every pair of natural numbers a and b, H is a regular set of valencies a and b exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the minimum of the sizes of Hx outside W over x outside H.

**Theorem 1.3 (classification_piecewise).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.classification_piecewise`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.classification_piecewise` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. Assume W is a subgroup. For every pair of natural numbers a and b, H is a regular set of valencies a and b exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the size of H if W is contained in H and the size of H outside W otherwise.

**Definition 1.4 (block).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The union of the double cosets of x and of its image under iota.

**Theorem 1.5 (block_eq_of_mem).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_eq_of_mem`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_eq_of_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x y : G}, y ∈ block α H x → block α H y = block α H x

**Theorem 1.6 (block_stable).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_stable`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), Stable (iota α) (block α H x)

**Theorem 1.7 (block_outside).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_outside`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, x ∉ H → block α H x ⊆ (↑H)ᶜ

**Theorem 1.8 (coset_in_block).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.coset_in_block`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.coset_in_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} {H : Subgroup G} {x y : G}, y ∈ block α H x → rightCoset H y ⊆ block α H x

**Theorem 1.9 (paired_block_selection).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.paired_block_selection`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.paired_block_selection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) ≠ D H x → ∀ b ≤ (rightCoset H x \ omega α).ncard, RowSelection H (iota α) (block α H x) (block α H x \ omega α) b

**Theorem 1.10 (stable_block_selection).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.stable_block_selection`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.stable_block_selection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) = D H x → ∀ (b : ℕ), (∀ y ∈ D H x, b ≤ (rightCoset H y \ omega α).ncard) → (b % 2 = 0 ∨ Nat.card ↑(Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α) → RowSelection H (iota α) (block α H x) (block α H x \ omega α) b

**Theorem 1.11 (selection_card).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.selection_card`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.selection_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {H : Subgroup G} {x : G} {S : Set G}, S ⊆ D H x → ∀ (b : ℕ), (∀ y ∈ D H x, (S ∩ rightCoset H y).ncard = b) → S.ncard = Nat.card ↑(Rows H (D H x)) * b

**Theorem 1.12 (odd_selection_block_condition).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.odd_selection_block_condition`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.odd_selection_block_condition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, x ∉ H → D H (iota α x) = D H x → ∀ {b : ℕ}, b % 2 ≠ 0 → ExternalSelection α H b → Nat.card ↑(Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α

**Theorem 1.13 (external_of_blocks).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_of_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_of_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (b : ℕ), (∀ x ∉ H, RowSelection H (iota α) (block α H x) (block α H x \ omega α) b) → ExternalSelection α H b

**Theorem 1.14 (external_classification).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_classification`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ExternalClassification α H

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_eq_of_mem`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_outside`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_stable`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.classification_lmin`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.classification_piecewise`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.coset_in_block`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_classification`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_of_blocks`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.odd_selection_block_condition`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.paired_block_selection`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.selection_card`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.stable_block_selection`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets](PairedDoubleCosets.md)
