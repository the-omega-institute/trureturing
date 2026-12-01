/- GID: D5/S3/Combinatorics/Graph/CycleSystems/ExclusiveLabels
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CycleSystems/ExclusiveLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tight card bounds force two path labels per book cycle-system member. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none (pinned Mathlib only).
TwoUnique: proof_shape: content; escape_witness: TwoUnique; consumers: mono, acyclic_of_twoUnique, bookToTree, book_label_card_two, card_add_one_le_labels, tight_members_card_two, treeToBook.
labels: proof_shape: bind-only; escape_witness: none; consumers: book_label_card_two, card_add_one_le_labels, labels_mono, tight_members_card_two, unavailable_after_erase, unique_mem_labels.
labels_mono: proof_shape: bind-only; escape_witness: none; consumers: card_add_one_le_labels, tight_members_card_two.
unique_mem_labels: proof_shape: bind-only; escape_witness: none; consumers: card_add_one_le_labels, tight_members_card_two.
unavailable_after_erase: proof_shape: bind-only; escape_witness: none; consumers: card_add_one_le_labels, tight_members_card_two.
TwoUnique.mono: proof_shape: bind-only; escape_witness: none; consumers: card_add_one_le_labels, tight_members_card_two.
card_add_one_le_labels: proof_shape: content; escape_witness: card_add_one_le_labels; consumers: book_label_card_two, tight_members_card_two.
tight_members_card_two: proof_shape: content; escape_witness: tight_members_card_two; consumers: book_label_card_two.
bookLabelFamily: proof_shape: content; escape_witness: bookLabelFamily; consumers: bookToTree, bookToTree_injective, book_label_card, book_label_card_two, book_label_image, book_label_twoUnique, treeToBook_rightInverse.
book_label_image: proof_shape: content; escape_witness: book_member_blocks; consumers: bookToTree_injective, book_label_card, book_label_twoUnique, treeToBook_rightInverse.
book_label_card: proof_shape: content; escape_witness: book_label_image; consumers: bookToTree, book_label_card_two.
book_label_twoUnique: proof_shape: content; escape_witness: book_circuit_iff; consumers: bookToTree, book_label_card_two.
book_label_card_two: proof_shape: content; escape_witness: tight_members_card_two; consumers: bookToTree, bookToTree_injective.
-/

import D5.S3.Combinatorics.Graph.CycleSystems.Book
import D5.S3.Combinatorics.Graph.CycleSystems.GraphicCycleSystem
import Batteries.Tactic.OpenPrivate

/-! Exclusive path labels in families attaining the cardinality bound. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CorryCycleSystems

open private blocks mem_blocks blocks_injective uniqueUnion_image_blocks
  from D5.S3.Combinatorics.Graph.CycleSystems.GraphicCycleSystem
open private page spoke_mem_page page_nonempty page_disjoint book_corank book_circuit_iff book_member_blocks
  from D5.S3.Combinatorics.Graph.CycleSystems.Book

open SimpleGraph

section
variable {α : Type} [DecidableEq α]

private def TwoUnique (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, S.Nonempty → ∃ i j, i ≠ j ∧ i ∈ UniqueUnion S ∧ j ∈ UniqueUnion S

private def labels (F : Finset (Finset α)) : Finset α := F.biUnion id

private theorem labels_mono {S F : Finset (Finset α)} (h : S ⊆ F) : labels S ⊆ labels F := by
  intro i hi
  obtain ⟨A, hA, hi⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨A, h hA, hi⟩

private theorem unique_mem_labels {F : Finset (Finset α)} {i : α} (hi : i ∈ UniqueUnion F) :
    i ∈ labels F := by
  obtain ⟨A, hA, _⟩ := id hi
  exact Finset.mem_biUnion.mpr ⟨A, hA.1, hA.2⟩

private theorem unavailable_after_erase {F : Finset (Finset α)} {i : α} {A : Finset α}
    (hi : i ∈ UniqueUnion F) (hA : A ∈ F) (hiA : i ∈ A) : i ∉ labels (F.erase A) := by
  obtain ⟨B, _, hu⟩ := id hi
  intro hm
  obtain ⟨C, hC, hiC⟩ := Finset.mem_biUnion.mp hm
  rw [Finset.mem_erase] at hC
  exact hC.1 ((hu C ⟨hC.2, hiC⟩).trans (hu A ⟨hA, hiA⟩).symm)

omit [DecidableEq α] in
private theorem TwoUnique.mono {S F : Finset (Finset α)} (h : TwoUnique F) (hS : S ⊆ F) :
    TwoUnique S := fun T hT => h T (hT.trans hS)

private theorem card_add_one_le_labels (F : Finset (Finset α)) (h : TwoUnique F) (hne : F.Nonempty) :
    F.card + 1 ≤ (labels F).card := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  obtain ⟨i,j,hij,hi,hj⟩ := h F Finset.Subset.rfl hne
  obtain ⟨A, ⟨hA, hiA⟩, _⟩ := id hi
  have hs := Finset.erase_subset A F
  have hcard := Finset.card_erase_add_one hA
  by_cases hne' : (F.erase A).Nonempty
  · have hlower := ih (F.erase A) (Finset.erase_ssubset hA) (h.mono hs) hne'
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨labels_mono hs, fun heq =>
        unavailable_after_erase hi hA hiA (heq ▸ unique_mem_labels hi)⟩)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne', Finset.card_empty] at hcard
    have hs' : ({i,j} : Finset α) ⊆ labels F := by
      exact Finset.insert_subset_iff.mpr ⟨unique_mem_labels hi, Finset.singleton_subset_iff.mpr (unique_mem_labels hj)⟩
    have hl := Finset.card_le_card hs'
    simp [hij] at hl
    omega

private theorem tight_members_card_two (F : Finset (Finset α)) (h : TwoUnique F)
    (htight : (labels F).card = F.card + 1) {A : Finset α} (hA : A ∈ F) :
    A.card = 2 := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases hne : (F.erase A).Nonempty
  · have hB : ∃ B ∈ F, B ≠ A ∧ ∃ i ∈ B, i ∈ UniqueUnion F := by
      by_contra! hn
      obtain ⟨i,j,hij,hi,hj⟩ := h F Finset.Subset.rfl ⟨A,hA⟩
      have hor (k : α) (hk : k ∈ UniqueUnion F) : k ∈ A := by
        obtain ⟨B, ⟨hB, hkB⟩, _⟩ := id hk
        by_cases he : B = A
        · simpa [he] using hkB
        exact (hn B hB he k hkB hk).elim
      have hsub : insert i (insert j (labels (F.erase A))) ⊆ labels F := by
        simp [Finset.insert_subset_iff, unique_mem_labels hi, unique_mem_labels hj,
          labels_mono (Finset.erase_subset A F)]
      have hcard := Finset.card_le_card hsub
      simp [Finset.card_insert_of_notMem, hij,
        unavailable_after_erase hi hA (hor i hi), unavailable_after_erase hj hA (hor j hj)] at hcard
      have hh := card_add_one_le_labels _ (h.mono (Finset.erase_subset A F)) hne
      have he := Finset.card_erase_add_one hA
      omega
    obtain ⟨B,hB,hBA,i,hiB,hi⟩ := hB
    have hm : A ∈ F.erase B := Finset.mem_erase.mpr ⟨Ne.symm hBA,hA⟩
    have hs := Finset.erase_subset B F
    have hl := card_add_one_le_labels _ (h.mono hs) ⟨A,hm⟩
    have hu := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨labels_mono hs, fun heq =>
        unavailable_after_erase hi hB hiB (heq ▸ unique_mem_labels hi)⟩)
    have he := Finset.card_erase_add_one hB
    exact ih (F.erase B) (Finset.erase_ssubset hB) (h.mono hs) (by omega) hm
  · have he := Finset.insert_erase hA
    rw [Finset.not_nonempty_iff_eq_empty.mp hne] at he
    rw [← he] at htight
    simpa [labels] using htight

end

private def bookLabelFamily {m : ℕ} (F : CycleSystems (book m)) : Finset (Finset (Option (Fin m))) :=
  (Finset.univ : Finset (Finset (Option (Fin m)))).filter fun A => blocks page A ∈ F.val

private theorem book_label_image {m : ℕ} (F : CycleSystems (book m)) :
    (bookLabelFamily F).image (blocks page) = F.val := by
  ext A
  constructor
  · intro h
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hT).2
  · intro h
    obtain ⟨T,rfl⟩ := book_member_blocks (F.prop.2.1 _ h)
    exact Finset.mem_image.mpr ⟨T, by simp [bookLabelFamily, h], rfl⟩

private theorem book_label_card {m : ℕ} (F : CycleSystems (book m)) : (bookLabelFamily F).card = m := by
  have h := F.prop.1
  rw [book_corank, ← book_label_image F, Finset.card_image_of_injective _
    (blocks_injective page_disjoint page_nonempty)] at h
  exact h

private theorem book_label_twoUnique {m : ℕ} (F : CycleSystems (book m)) :
    TwoUnique (bookLabelFamily F) := by
  intro S hS hne
  have hs : S.image (blocks page) ⊆ F.val := by
    rw [← book_label_image F]
    exact Finset.image_subset_image hS
  obtain ⟨C,hC,hu⟩ := F.prop.2.2 _ hs (hne.image _)
  obtain ⟨i,j,hij,rfl⟩ := book_circuit_iff.mp hC
  refine ⟨i,j,hij,?_,?_⟩
  · exact (uniqueUnion_image_blocks page_disjoint page_nonempty S (spoke_mem_page i)).mp
      (hu (mem_blocks.mpr ⟨i,by simp,spoke_mem_page i⟩))
  · exact (uniqueUnion_image_blocks page_disjoint page_nonempty S (spoke_mem_page j)).mp
      (hu (mem_blocks.mpr ⟨j,by simp,spoke_mem_page j⟩))

private theorem book_label_card_two {m : ℕ} (F : CycleSystems (book m))
    {A : Finset (Option (Fin m))} (hA : A ∈ bookLabelFamily F) : A.card = 2 := by
  have h := book_label_twoUnique F
  apply tight_members_card_two _ h _ hA
  have hcard := book_label_card F
  have hlow := card_add_one_le_labels _ h ⟨A,hA⟩
  have hu := Finset.card_le_univ (labels (bookLabelFamily F))
  simp at hu
  omega

end D5.S3.Combinatorics.Graph.CorryCycleSystems
