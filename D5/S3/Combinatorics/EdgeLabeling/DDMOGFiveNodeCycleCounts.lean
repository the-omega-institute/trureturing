/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Least counts of triangles, squares, and pentagons for five attachment nodes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFourCycles
import Batteries.Tactic.OpenPrivate

/-! The five-attachment case of Question 1.9 of arXiv:2611.10196v1 at lengths three through five. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts

open DDMOGThreeNodeOrnaments DDMOGFiveNodeFamilies
open DDMOGFiveNodeFiveCycles DDMOGFiveNodeFourCycles

open private fifteen_impossible from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFiveCycles
open private square_sign_cards from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFourCycles

/-- Counts of common-length directed cycles that form an unshifted five-node ornament
over some finite oriented DDM base with its specified consecutive DDM labeling. -/
def fiveNodeCycleCounts (L : ℕ) : Set ℕ := {p | L ∈ fiveNodeLengths p}

private theorem labelCount_ge {α : Type*} [Fintype α] {m a : ℕ}
    (e : α ≃ Fin m) (w : α → ℤ) (five : (magnitudes w).card = 5)
    (sizes : ∀ k ∈ magnitudes w, a ≤ (group w k).card) : 5 * a ≤ m := by
  calc
    5 * a = ∑ k ∈ magnitudes w, a := by simp [five]
    _ ≤ ∑ k ∈ magnitudes w, (group w k).card := sum_le_sum sizes
    _ = m := card_groups e w

private theorem labelCount_gt_fifteen {α : Type*} [Fintype α] {m n : ℕ}
    (e : α ≃ Fin m) (w : α → ℤ) (bal : Balanced n e w)
    (five : (magnitudes w).card = 5) (fits : ∀ v, 0 < (w v).natAbs ∧ (w v).natAbs ≤ n)
    (sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card) : 15 < m := by
  have bounds (k : ℕ) (hk : k ∈ magnitudes w) : 0 < k ∧ k ≤ n := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact fits v
  have subset : magnitudes w ⊆ Icc 1 n := fun k hk => mem_Icc.mpr ⟨
    (bounds k hk).1, (bounds k hk).2⟩
  have hn : 5 ≤ n := by simpa [five] using card_le_card subset
  have enough := labelCount_ge e w five sizes
  by_contra! h
  obtain rfl : m = 15 := by omega
  exact fifteen_impossible e w hn bal five (fun k hk => (bounds k hk).1)

/-- At common lengths three, four and five, the attained minimum cycle counts
for five attachment vertices are seven, five and four, respectively. -/
theorem fiveNode_minimum_cycle_counts (L : ℕ) (h₃ : 3 ≤ L) (h₅ : L ≤ 5) :
    IsLeast (fiveNodeCycleCounts L) (if L = 3 then 7 else if L = 4 then 5 else 4) := by
  constructor
  · interval_cases L
    · exact (fiveNode_minimum_lengths_ge_six (p := 7) (by decide)).1.1
    · obtain ⟨hG, hg, h, hh⟩ := fiveCycles_fiveNode_minimum.2
      exact ⟨by decide, Fin 5, inferInstance, ⊥, _, h, hG, hg, hh⟩
    · obtain ⟨hG, hg, h, hh⟩ := fourCycles_fiveNode_minimum.2
      exact ⟨by decide, Fin 5, inferInstance, ⊥, _, h, hG, hg, hh⟩
  · rintro p ⟨_, V, _, G, g, h, hG, hg, hh⟩
    letI : NeZero L := ⟨by omega⟩
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment h₃ hG hg).mpr ⟨h, hh⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    obtain ⟨fits, bal, five⟩ := (cycleLabelAt_iff h₃ _ e).mp ho
    have pos (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) : 0 < k := by
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact (fits v).1
    have sizes (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) :
        3 ≤ (group (rowWeight e) k).card := group_card_ge_three e _ bal hk (pos k hk)
    by_cases h₄ : L = 4
    · subst L
      have squareSizes (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) :
          4 ≤ (group (rowWeight e) k).card := by
        have three := sizes k hk
        have cards := card_group (rowWeight e) (pos k hk)
        have signs := square_sign_cards e k
        omega
      have enough := labelCount_ge e _ five squareSizes
      simp only [show (4 : ℕ) ≠ 3 by decide, if_false, if_true]
      omega
    · have enough := labelCount_gt_fifteen e _ bal five fits sizes
      rcases (show L = 3 ∨ L = 5 by omega) with rfl | rfl
      · have notSix : p ≠ 6 := fun hp =>
          no_triangles_of_mod_four_two e (fun v => (fits v).1) bal (by omega)
        simp only [if_true]
        omega
      · simp only [show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, if_false]
        omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts
