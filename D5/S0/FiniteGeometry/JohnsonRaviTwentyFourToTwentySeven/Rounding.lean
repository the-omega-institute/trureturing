/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directional loss under majority rounding and its split over the two error sets. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyLocalGeometry
import Mathlib.Data.Finset.SymmDiff
import Mathlib.GroupTheory.Coset.Card

/-! Directional loss under majority rounding and its split over the two error sets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.Rounding

open Finset
open scoped BigOperators Pointwise symmDiff

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem loss_eq_card_filter (B : Finset G) (a : G) :
    B.card - shiftCount B a = (B.filter fun x => a + x ∉ B).card := by
  have h := card_filter_add_card_filter_not (s := B) (fun x => a + x ∈ B)
  unfold shiftCount
  omega

omit [AddCommGroup G] in
private theorem card_symmDiff_map (e : G ≃ G) (B C : Finset G) :
    (B.map e.toEmbedding ∆ C.map e.toEmbedding).card = (B ∆ C).card := by
  rw [map_eq_image, map_eq_image]
  change (B.image e ∆ C.image e).card = (B ∆ C).card
  rw [← image_symmDiff _ _ e.injective, card_image_of_injective _ e.injective]

private theorem card_symmDiff_translated (B : Finset G) (a : G) :
    (B ∆ B.map (Equiv.addLeft (-a)).toEmbedding).card = 2 * (B.card - shiftCount B a) := by
  let T := B.map (Equiv.addLeft (-a)).toEmbedding
  change (B ∆ T).card = _
  have hT : T.card = B.card := card_map _
  have hsdiff : B \ T = B.filter (fun x => a + x ∉ B) := by
    ext x
    simp [T, mem_map_equiv]
  have hdisj : Disjoint (B \ T) (T \ B) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hdisj, ← card_sdiff_comm hT.symm,
    hsdiff, ← loss_eq_card_filter]
  omega

omit [AddCommGroup G] in
private theorem card_symmDiff_triangle (B C D : Finset G) :
    (B ∆ D).card ≤ (B ∆ C).card + (C ∆ D).card :=
  (card_le_card (symmDiff_triangle B C D)).trans (card_union_le _ _)

/-- The directional loss increases by at most the number of changed points.
Swapping the two finsets gives the reverse bound. -/
private theorem loss_le_loss_add_card_symmDiff (B B₀ : Finset G) (a : G) :
    B.card - shiftCount B a ≤ B₀.card - shiftCount B₀ a + (B ∆ B₀).card := by
  let e := Equiv.addLeft (-a)
  have h₁ := card_symmDiff_triangle B B₀ (B₀.map e.toEmbedding)
  have h₂ := card_symmDiff_triangle B (B₀.map e.toEmbedding) (B.map e.toEmbedding)
  rw [card_symmDiff_map, symmDiff_comm B₀ B] at h₂
  have hB := card_symmDiff_translated B a
  have hB₀ := card_symmDiff_translated B₀ a
  change (B ∆ B.map e.toEmbedding).card = _ at hB
  change (B₀ ∆ B₀.map e.toEmbedding).card = _ at hB₀
  omega

/-- A direction has zero loss exactly when translation preserves membership. -/

theorem loss_eq_zero_iff_stabilizes (B : Finset G) (a : G) :
    B.card - shiftCount B a = 0 ↔ ∀ x, a + x ∈ B ↔ x ∈ B := by
  have hcard := card_symmDiff_translated B a
  have hzero :
      B.card - shiftCount B a = 0 ↔ B ∆ B.map (Equiv.addLeft (-a)).toEmbedding = ∅ := by
    rw [← card_eq_zero]
    omega
  rw [hzero, symmDiff_eq_empty]
  exact ⟨fun h x => by simpa [mem_map_equiv] using (congrArg (x ∈ ·) h).symm,
    fun h => ext fun x => by simpa [mem_map_equiv] using (h x).symm⟩

private theorem loss_split (B C : Finset G) (a : G)
    (h : ∀ x, a + x ∈ C ↔ x ∈ C) :
    B.card - shiftCount B a =
      ((B \ C).card - shiftCount (B \ C) a) +
        ((B ∩ C).card - shiftCount (B ∩ C) a) := by
  let M := B.filter (fun x => a + x ∉ B)
  have hout : (B \ C).filter (fun x => a + x ∉ B \ C) = M \ C := by
    ext x
    simp only [M, mem_filter, mem_sdiff, h x]
    tauto
  have hin : (B ∩ C).filter (fun x => a + x ∉ B ∩ C) = M ∩ C := by
    ext x
    simp only [M, mem_filter, mem_inter, h x]
    tauto
  simp only [loss_eq_card_filter, hout, hin]
  exact (card_sdiff_add_card_inter M C).symm

/-- For a shift stabilizing the rounded set, the excess and missing points
contribute their own directional losses. -/
theorem loss_eq_loss_sdiff_add_loss_sdiff [Fintype G] (B B₀ : Finset G) (a : G)
    (h : ∀ x, a + x ∈ B₀ ↔ x ∈ B₀) :
    B.card - shiftCount B a =
      ((B \ B₀).card - shiftCount (B \ B₀) a) +
        ((B₀ \ B).card - shiftCount (B₀ \ B) a) := by
  have hout : (B ∩ B₀)ᶜ \ B₀ = B₀ᶜ := by
    ext x
    simp only [mem_sdiff, mem_compl, mem_inter]
    tauto
  have hin : (B ∩ B₀)ᶜ ∩ B₀ = B₀ \ B := by
    ext x
    simp only [mem_sdiff, mem_compl, mem_inter]
    tauto
  have hsplit := loss_split (B ∩ B₀)ᶜ B₀ a h
  rw [Twenty.loss_compl_general, hout, hin, Twenty.loss_compl_general,
    (loss_eq_zero_iff_stabilizes B₀ a).mpr h, zero_add] at hsplit
  rw [loss_split B B₀ a h, hsplit]

omit [DecidableEq G] in
private theorem card_dvd_of_stabilized (H : AddSubgroup G) (S : Finset G)
    (hH : ∀ h ∈ H, ∀ x, h + x ∈ S ↔ x ∈ S) :
    Nat.card H ∣ S.card := by
  have hcosets : (S : Set G) + (H : Set G) = (S : Set G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, h, hh, rfl⟩ := Set.mem_add.mp hx
      simpa only [add_comm, mem_coe] using (hH h hh s).mpr hs
    · intro hx
      exact Set.mem_add.mpr ⟨x, hx, 0, H.zero_mem, add_zero x⟩
  have h := AddSubgroup.card_add_eq_card_addSubgroup_add_card_quotient H (S : Set G)
  rw [hcosets] at h
  change Nat.card S = _ at h
  rw [Nat.card_eq_finsetCard] at h
  exact ⟨_, h⟩

/-- If membership in a finset is constant on the cosets of H, each shift loses
a multiple of the subgroup order. The tested shift is arbitrary. -/
private theorem card_addSubgroup_dvd_loss (H : AddSubgroup G) (B₀ : Finset G) (a : G)
    (hH : ∀ h ∈ H, ∀ x, h + x ∈ B₀ ↔ x ∈ B₀) :
    Nat.card H ∣ B₀.card - shiftCount B₀ a := by
  rw [loss_eq_card_filter]
  apply card_dvd_of_stabilized H
  intro h hh x
  have hadd : a + (h + x) = h + (a + x) := add_left_comm a h x
  simp only [mem_filter, hadd, hH h hh]

/-- A comparison loss plus rounding error below one coset forces zero rounded loss. -/
theorem loss_eq_zero_of_loss_add_card_symmDiff_lt (H : AddSubgroup G)
    (B B₀ : Finset G) (a : G) (hH : ∀ h ∈ H, ∀ x, h + x ∈ B₀ ↔ x ∈ B₀)
    (hsmall : B.card - shiftCount B a + (B ∆ B₀).card < Nat.card H) :
    B₀.card - shiftCount B₀ a = 0 := by
  apply Nat.eq_zero_of_dvd_of_lt (card_addSubgroup_dvd_loss H B₀ a hH)
  have hbound := loss_le_loss_add_card_symmDiff B₀ B a
  rw [symmDiff_comm B₀ B] at hbound
  exact hbound.trans_lt hsmall

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.Rounding
