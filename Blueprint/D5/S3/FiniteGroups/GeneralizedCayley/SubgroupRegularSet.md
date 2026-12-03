# Subgroup Regular Set

## Abstract

Exact classification of regular subgroups in generalized Cayley graphs.

The minimum admissible size of an exterior right coset is the exact exterior bound. For a proper subgroup H of a finite group, when W is a subgroup, this minimum equals the piecewise capacity in Lemma 4.1 and Definition 4.4 of Khaefi–Seiedali. If W is contained in H, every exterior right coset avoids W and has size |H|. Otherwise, for any right coset that meets W, right multiplication by an element of its intersection with W identifies H outside W with the admissible part of that coset. Disjoint cosets have size |H|, and an element of W outside H supplies an exterior coset that attains the smaller bound. Substituting the paper’s capacity identity into the theorem gives the same existence criterion in the notation of Theorem 4.7 for every subgroup W of the indicated form.

**Theorem 1.1 (classification_lmin).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.classification_lmin`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.classification_lmin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. For every pair of natural numbers a and b, H is an (a,b)-regular set in some admissible generalized Cayley graph exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the minimum of the sizes of Hx outside W over x outside H.

**Theorem 1.2 (result).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result` (`✓ std3`). ∎

*Resolves.* `Problems/khaefi-seiedali-generalized-cayley-regular-subgroups` (proved) by `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khaefi-seiedali-generalized-cayley-regular-subgroups","declaration_gid":"D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. Assume W is a subgroup. For every pair of natural numbers a and b, H is an (a,b)-regular set in some admissible generalized Cayley graph exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the minimum of the sizes of Hx outside W over x outside H.

**Definition 1.3 (block).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The union of the double cosets of x and of its image under iota.

**Theorem 1.4 (block_eq_of_mem).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_eq_of_mem`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_eq_of_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x y : G}, y ∈ block α H x → block α H y = block α H x

**Theorem 1.5 (block_stable).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_stable`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), Stable (iota α) (block α H x)

**Theorem 1.6 (block_outside).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_outside`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.block_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, x ∉ H → block α H x ⊆ (↑H)ᶜ

**Theorem 1.7 (coset_in_block).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.coset_in_block`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.coset_in_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} {H : Subgroup G} {x y : G}, y ∈ block α H x → rightCoset H y ⊆ block α H x

**Theorem 1.8 (paired_block_selection).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.paired_block_selection`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.paired_block_selection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) ≠ D H x → ∀ b ≤ (rightCoset H x \ omega α).ncard, RowSelection H (iota α) (block α H x) (block α H x \ omega α) b

**Theorem 1.9 (stable_block_selection).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.stable_block_selection`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.stable_block_selection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) = D H x → ∀ (b : ℕ), b ≤ (rightCoset H x \ omega α).ncard → (b % 2 = 0 ∨ Nat.card ↑(Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α) → RowSelection H (iota α) (block α H x) (block α H x \ omega α) b

**Theorem 1.10 (selection_card).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.selection_card`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.selection_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [Fintype G] [inst : Group G] {H : Subgroup G} {x : G} {S : Set G}, S ⊆ D H x → ∀ (b : ℕ), (∀ y ∈ D H x, (S ∩ rightCoset H y).ncard = b) → S.ncard = Nat.card ↑(Rows H (D H x)) * b

**Theorem 1.11 (odd_selection_block_condition).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.odd_selection_block_condition`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.odd_selection_block_condition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

For b = 1 this gives the stable-block necessity direction of Lemma 2.2 of Khaefi–Seiedali. ∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, x ∉ H → D H (iota α x) = D H x → ∀ {b : ℕ}, b % 2 ≠ 0 → ExternalSelection α H b → Nat.card ↑(Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α

**Theorem 1.12 (external_of_blocks).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_of_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_of_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (b : ℕ), (∀ x ∉ H, RowSelection H (iota α) (block α H x) (block α H x \ omega α) b) → ExternalSelection α H b

**Theorem 1.13 (external_classification).**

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
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.coset_in_block`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_classification`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.external_of_blocks`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.odd_selection_block_condition`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.paired_block_selection`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.selection_card`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.stable_block_selection`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets](PairedDoubleCosets.md)
