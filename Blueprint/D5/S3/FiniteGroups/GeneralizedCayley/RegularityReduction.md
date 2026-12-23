# Regularity Reduction

## Abstract

Internal and exterior selections characterize subgroup regularity.

Split the connection set into its part in H and its exterior part. For an involutory automorphism and an invariant subgroup H, the perfect-code condition is equivalent to an invariant selection outside H and W with exactly one point in each exterior right coset.

**Definition 1.1 (ExternalSelection).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.ExternalSelection`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.ExternalSelection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose an invariant set outside H and W with exactly b entries in each exterior right coset.

**Theorem 1.2 (regular_split).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.regular_split`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.regular_split` (`✓ std3`). ∎

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

This is the split in Lemma 2.1 of Khaefi–Seiedali. ∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (a b : ℕ), SubgroupRegularSet α H a b ↔ (∃ S ⊆ ↑H \ omega α, Stable (iota α) S ∧ S.ncard = a) ∧ ExternalSelection α H b

**Theorem 1.3 (perfect_iff_external).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.perfect_iff_external`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.perfect_iff_external` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → (SubgroupPerfectCode α H ↔ ExternalSelection α H 1)

**Definition 1.4 (ExternalClassification).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.ExternalClassification`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.ExternalClassification` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every natural number b, an exterior selection of degree b exists exactly when the natural cardinality (Set.ncard) of every exterior right coset after removing W is at least b and one of the following holds. Either b is even, or there is an exterior selection of one point in each exterior right coset.

**Theorem 1.5 (classification_of_external).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.classification_of_external`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.classification_of_external` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Fintype G] [inst_1 : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ↑H ≠ Set.univ → ExternalClassification α H → ∀ (a b : ℕ), SubgroupRegularSet α H a b ↔ a ≤ (↑H \ omega α).ncard ∧ b ≤ Lmin α H ∧ (a % 2 = 0 ∨ Nonempty ↑((↑H).inter (Omega α))) ∧ (b % 2 = 0 ∨ SubgroupPerfectCode α H)

**Definition 1.6 (cardSet).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.cardSet`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.cardSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Natural cardinality of a set in the finite group.

**Definition 1.7 (claim).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.claim`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

Let G be a finite group, α an involutory automorphism, and H a proper α-invariant subgroup. Assume W is a subgroup. For every pair of natural numbers a and b, H is an (a,b)-regular set in some admissible generalized Cayley graph exactly when a is at most the size of H outside W, b is at most the exterior capacity, a is even or H contains a point of Omega, and b is even or H is a subgroup perfect code. The exterior capacity is the minimum of the sizes of Hx outside W over x outside H.

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.ExternalClassification`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.ExternalSelection`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.cardSet`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.claim`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.classification_of_external`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.perfect_iff_external`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction.regular_split`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells](DiagonalCells.md)
