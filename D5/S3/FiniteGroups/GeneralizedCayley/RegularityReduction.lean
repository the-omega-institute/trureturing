/- GID: D5/S3/FiniteGroups/GeneralizedCayley/RegularityReduction
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/RegularityReduction
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Internal and exterior selections characterize subgroup regularity. -/

import D5.S3.FiniteGroups.GeneralizedCayley.DiagonalCells

namespace D5.S3.FiniteGroups.GeneralizedCayley

open Set Function
open D5.S3.FiniteGroups.GeneralizedCayley.Selection (Stable)

variable {G : Type*} [Fintype G] [Group G]
variable {α : G ≃* G} (ha : Involutive α)
variable {H : Subgroup G} (hH : AlphaInvariant α H)

def ExternalSelection (α : G ≃* G) (H : Subgroup G) (b : ℕ) : Prop :=
  ∃ S ⊆ (H : Set G)ᶜ \ omega α, Stable (iota α) S ∧
    ∀ x ∉ H, (S ∩ rightCoset H x).ncard = b

private lemma rightCoset_subset_compl {x : G} (hx : x ∉ H) :
    rightCoset H x ⊆ (H : Set G)ᶜ := by
  rintro y ⟨h, hh, rfl⟩ hy
  have he := H.mul_mem (H.inv_mem hh) hy
  exact hx (by simpa using he)

include ha hH in
theorem regular_split (a b : ℕ) :
    SubgroupRegularSet α H a b ↔
      (∃ S ⊆ (H : Set G) \ omega α, Stable (iota α) S ∧ S.ncard = a) ∧
        ExternalSelection α H b := by
  constructor
  · rintro ⟨S, hS, hIn, hOut⟩
    obtain ⟨hd, hi⟩ := (admissible_iff ha).mp hS
    constructor
    · refine ⟨S ∩ H, ?_, ?_, ?_⟩
      · exact fun _ hy => ⟨hy.2, fun hw => Set.disjoint_left.mp hd hy.1 hw⟩
      · intro z
        change (iota α z ∈ S ∧ iota α z ∈ H) ↔ (z ∈ S ∧ z ∈ H)
        rw [hi z, iota_mem_iff ha hH z]
      · simpa [rightCoset_one] using (neighbor_count_rightCoset ha hH hS 1).symm.trans
          (hIn 1 H.one_mem)
    · refine ⟨S ∩ (H : Set G)ᶜ, ?_, ?_, ?_⟩
      · exact fun _ hy => ⟨hy.2, fun hw => Set.disjoint_left.mp hd hy.1 hw⟩
      · intro z
        change (iota α z ∈ S ∧ iota α z ∉ H) ↔ (z ∈ S ∧ z ∉ H)
        rw [hi z, iota_mem_iff ha hH z]
      · intro x hx
        rw [inter_assoc, inter_eq_right.mpr (rightCoset_subset_compl hx)]
        exact (neighbor_count_rightCoset ha hH hS x).symm.trans (hOut x hx)
  · rintro ⟨⟨I, hI, hi, hIc⟩, E, hE, he, hEc⟩
    have hS : Admissible α (I ∪ E) := (admissible_iff ha).mpr
      ⟨Set.disjoint_left.mpr fun z hz hw => hz.elim
        (fun hz => (hI hz).2 hw) (fun hz => (hE hz).2 hw),
      fun z => by change (_ ∨ _) ↔ (_ ∨ _); rw [hi z, he z]⟩
    refine ⟨I ∪ E, hS, ?_, ?_⟩
    · intro x hx
      rw [neighbor_count_rightCoset ha hH hS, (mem_iff_coset_eq H x).mp hx]
      have heq : (I ∪ E) ∩ (H : Set G) = I := by
        ext z
        constructor
        · rintro ⟨hz | hz, hH⟩
          · exact hz
          · exact False.elim ((hE hz).1 hH)
        · exact fun hz => ⟨Or.inl hz, (hI hz).1⟩
      rw [heq, hIc]
    · intro x hx
      rw [neighbor_count_rightCoset ha hH hS]
      have heq : (I ∪ E) ∩ rightCoset H x = E ∩ rightCoset H x := by
        ext z
        constructor
        · rintro ⟨hz | hz, hr⟩
          · exact False.elim (rightCoset_subset_compl hx hr (hI hz).1)
          · exact ⟨hz, hr⟩
        · exact fun ⟨hz, hr⟩ => ⟨Or.inr hz, hr⟩
      rw [heq, hEc x hx]

include ha hH in
theorem perfect_iff_external :
    SubgroupPerfectCode α H ↔ ExternalSelection α H 1 := by
  change SubgroupRegularSet α H 0 1 ↔ _
  rw [regular_split ha hH]
  have hex : ∃ S ⊆ (H : Set G) \ omega α, Stable (iota α) S ∧ S.ncard = 0 :=
    ⟨∅, empty_subset _, fun _ => by simp, by simp⟩
  exact and_iff_right hex

/-- A sufficient local block result has this selection criterion for the exterior. -/
def ExternalClassification (α : G ≃* G) (H : Subgroup G) : Prop :=
  ∀ b, ExternalSelection α H b ↔
    (∀ x ∉ H, b ≤ (rightCoset H x \ omega α).ncard) ∧
      (b % 2 = 0 ∨ ExternalSelection α H 1)

include ha hH in
theorem classification_of_external (hproper : (H : Set G) ≠ univ)
    (hExt : ExternalClassification α H) (a b : ℕ) :
    SubgroupRegularSet α H a b ↔
      a ≤ ((H : Set G) \ omega α).ncard ∧ b ≤ Lmin α H ∧
      (a % 2 = 0 ∨ Nonempty (Set.inter (H : Set G) (Omega α))) ∧
      (b % 2 = 0 ∨ SubgroupPerfectCode α H) := by
  rw [regular_split ha hH, select_internal ha hH,
    hExt b, ← le_Lmin_iff hproper b, ← perfect_iff_external ha hH]
  tauto

noncomputable def cardSet {G : Type*} [Fintype G] (s : Set G) : Nat := s.ncard

def claim : Prop :=
  ∀ (G : Type) [Fintype G] [Group G] (α : G ≃* G),
    (∀ g : G, α (α g) = g) →
    ∀ H : Subgroup G,
      (H : Set G) ≠ Set.univ → AlphaInvariant α H → OmegaIsSubgroup α →
      ∀ a b : Nat,
        SubgroupRegularSet α H a b ↔
          a ≤ cardSet ((H : Set G) \ omega α) ∧
          b ≤ Lmin α H ∧
          (a % 2 = 0 ∨ Nonempty (Set.inter (H : Set G) (Omega α))) ∧
          (b % 2 = 0 ∨ SubgroupPerfectCode α H)

theorem claim_of_external
    (h : ∀ (G : Type) [Fintype G] [Group G] (α : G ≃* G), Involutive α →
      ∀ H : Subgroup G, (H : Set G) ≠ univ → AlphaInvariant α H → OmegaIsSubgroup α →
        ExternalClassification α H) : claim := by
  intro G _ _ α ha H hp hH hW a b
  exact classification_of_external ha hH hp (h G α ha H hp hH hW) a b

end D5.S3.FiniteGroups.GeneralizedCayley
