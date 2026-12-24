/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionUniqueness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionUniqueness
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Six even-use points force both completing rows on support A. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionExample

/-! Uniqueness for the four rows of Research 23, comment 7860336947. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

private def forced : Finset ℕ := {18,20,26,27,38,45}

set_option maxRecDepth 8000 in
private theorem even_used : ∀ x ∈ forced, x ∈ exampleFour.biUnion id ∧
    ((exampleFour.filter fun B => x ∈ B).card : ZMod 2) = 0 := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem capacity : ∀ i : Fin 56, i ≠ 0 → i ≠ 1 → i ≠ 3 → i ≠ 25 →
    (forced ∩ exampleRow i).card ≤ 3 ∧
    (3 ≤ (forced ∩ exampleRow i).card → i = 41 ∨ i = 43) := by
  decide +kernel

private theorem candidate {X : Finset ℕ} (xr : X ∈ exampleDesign) (xs : X ∉ exampleFour) :
    (forced ∩ X).card ≤ 3 ∧ (3 ≤ (forced ∩ X).card → X ∈ examplePair) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp xr
  obtain ⟨le,h⟩ := capacity i (by rintro rfl; exact xs (by simp [exampleFour]))
    (by rintro rfl; exact xs (by simp [exampleFour]))
    (by rintro rfl; exact xs (by simp [exampleFour]))
    (by rintro rfl; exact xs (by simp [exampleFour]))
  refine ⟨le,fun ge => ?_⟩
  rcases h ge with rfl | rfl <;> simp [examplePair]

theorem example_completion_unique (T : Finset (Finset ℕ))
    (h : CompletesTwo exampleDesign exampleFour T) : T = examplePair := by
  obtain ⟨X,xr,Y,yr,xs,ys,ne,rfl,o⟩ := h
  have cover : forced ⊆ (forced ∩ X) ∪ (forced ∩ Y) := by
    intro x hx
    rw [mem_union,mem_inter,mem_inter]
    by_cases hy : x ∈ Y
    · exact Or.inr ⟨hx,hy⟩
    obtain ⟨used,even⟩ := even_used x hx
    obtain ⟨A,ha,ax⟩ := mem_biUnion.mp used
    have parity := (odd_insert_iff (insert Y exampleFour) X (by simp [ne,xs])).mp o
    refine Or.inl ⟨hx,(parity A (mem_insert_of_mem ha) x ax).mpr ?_⟩
    simpa only [filter_insert,if_neg hy] using even
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have size : forced.card = 6 := by decide +kernel
  obtain ⟨lx,cx⟩ := candidate xr xs
  obtain ⟨ly,cy⟩ := candidate yr ys
  apply eq_of_subset_of_card_le (insert_subset (cx (by omega))
    (singleton_subset_iff.mpr (cy (by omega))))
  rw [card_pair ne]
  exact card_insert_le _ _ |>.trans (by simp)

end CPECCBridge.Biplane
