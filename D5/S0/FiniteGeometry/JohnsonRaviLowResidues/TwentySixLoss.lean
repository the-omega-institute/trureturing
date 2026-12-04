/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixLoss
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixLoss
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Loss bound for all low shifts at residues twenty-six and fifty-five. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixStability
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixOrdinary
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrapped
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open Endpoint WeightedBasis Residue25
open Distance26Edit
open scoped BigOperators symmDiff Classical

attribute [local instance] LowResidues.CappedAxes.submoduleFintype

/-- Bound the loss of all low shifts by rounding along a minimum-loss
independent family of four shifts from the same set. -/
theorem low_loss26 {n : ℕ} (L B : Finset (Ambient n))
    (hL : 28 ≤ L.card) (hlow : ∀ u ∈ L, B.card - shiftCount B u ≤ 25)
    (hr : B.card % 81 = 26 ∨ B.card % 81 = 55) :
    26 * (L.card - 26) ≤ ∑ u ∈ L, (B.card - shiftCount B u) := by
  classical
  let loss (u : Ambient n) := B.card - shiftCount B u
  obtain ⟨f, iMax, hfL, hf, hmin, hmax, _⟩ :=
    exists_min_weight_independent_with_max (K := F) (by decide) L loss
      (exists_four_linearlyIndependent_of_card_gt_27 L (by omega))
  have hn : 4 ≤ n := by
    have hd := hf.fintype_card_le_finrank
    change 4 ≤ Module.finrank F (Fin n → F) at hd
    rwa [Module.finrank_fin_fun] at hd
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  let X := B \ C
  let Y := C \ B
  let e := (coordinates H).toAddEquiv
  have hbasis (i : Fin 4) : loss (f i) ≤ 25 := hlow _ (hfL i)
  have hround (a : Ambient n) (ha : a ∈ L) (x : Ambient n) :
      a + x ∈ C ↔ x ∈ C := majority_stable_of_cap25 B hf hbasis (hlow a ha) x
  have hsplit (u : Ambient n) (hu : u ∈ L) :
      loss u = (X.card - shiftCount X u) + (Y.card - shiftCount Y u) :=
    Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C u (hround u hu)
  have hsum : (∑ u ∈ L, loss u) =
      (∑ u ∈ L, (X.card - shiftCount X u)) + (∑ u ∈ L, (Y.card - shiftCount Y u)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl hsplit
  obtain ⟨hH, hC, herr⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  change Nat.card H = 81 at hH
  change 81 ∣ C.card at hC
  change (B ∆ C).card ≤ ∑ i, loss (f i) at herr
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff] at herr
  have hbudget : (∑ i, loss (f i)) ≤ 100 := by
    calc
      _ ≤ ∑ _ : Fin 4, (25 : ℕ) := sum_le_sum fun i _ => hbasis i
      _ = _ := by decide
  have hedit : X.card + Y.card ≤ 100 := herr.trans hbudget
  have hfiber (w) : (productFiber e X w).card ≤ 40 ∧ (productFiber e Y w).card ≤ 40 := by
    have h := ((capped_edit_fiber_profile B f hf).2.1 w).2.1
    change (productFiber e X w).card + (productFiber e Y w).card ≤ 40 at h
    omega
  have hcost : (∑ w, cap25Cost (productFiber e X w).card) +
      (∑ w, cap25Cost (productFiber e Y w).card) ≤ 100 :=
    (cap25_edit_budget B f hf hbasis).trans hbudget
  have hbalance : B.card + Y.card = C.card + X.card := by
    have hx := card_sdiff_add_card_inter B C
    have hy := card_sdiff_add_card_inter C B
    rw [inter_comm C B] at hy
    change X.card + _ = _ at hx
    change Y.card + _ = _ at hy
    omega
  have hbranch : max X.card Y.card = min X.card Y.card + 26 ∨
      max X.card Y.card = min X.card Y.card + 55 := by
    obtain ⟨d, hd⟩ := hC
    have hrem := Nat.mod_add_div B.card 81
    rcases hr with h | h <;> omega
  have horizontal (T : Finset (Ambient n)) (hmass : 55 ≤ T.card ∧ T.card ≤ 77)
      (hcap : ∀ w, (productFiber e T w).card ≤ 40) (hhor : ∀ a ∈ L, a ∈ H) :
      26 * (L.card - 26) ≤ ∑ a ∈ L, (T.card - shiftCount T a) := by
    have h := wrapped26_horizontal_loss L T hH hhor hL hmass.1 hmass.2 hcap
    omega
  change 26 * (L.card - 26) ≤ ∑ u ∈ L, loss u
  rw [hsum]
  rcases le_total Y.card X.card with hYX | hXY
  · rw [max_eq_left hYX, min_eq_right hYX] at hbranch
    rcases hbranch with hOrd | hWrap
    · exact ordinary26_loss L X Y hn hH hL hOrd hedit hfiber hcost
        (fun u hu => by
          have hs := hsplit u hu
          have hb : loss u ≤ 25 := hlow u hu
          omega)
    · by_cases hhor : ∀ u ∈ L, u ∈ H
      · exact (horizontal X (by omega) (fun w => (hfiber w).1) hhor).trans
          (Nat.le_add_right _ _)
      · push Not at hhor
        exact wrapped_transverse26 L B X Y f iMax hfL hf hmin hmax hlow hround
          (Or.inl ⟨rfl, rfl⟩) hL hhor (by omega)
  · rw [max_eq_right hXY, min_eq_left hXY] at hbranch
    rw [add_comm]
    rcases hbranch with hOrd | hWrap
    · rw [add_comm] at hedit hcost
      exact ordinary26_loss L Y X hn hH hL hOrd hedit
        (fun w => ⟨(hfiber w).2, (hfiber w).1⟩) hcost
        (fun u hu => by
          have hs := hsplit u hu
          have hb : loss u ≤ 25 := hlow u hu
          omega)
    · by_cases hhor : ∀ u ∈ L, u ∈ H
      · exact (horizontal Y (by omega) (fun w => (hfiber w).2) hhor).trans
          (Nat.le_add_right _ _)
      · push Not at hhor
        exact wrapped_transverse26 L B Y X f iMax hfL hf hmin hmax hlow hround
          (Or.inr ⟨rfl, rfl⟩) hL hhor (by omega)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
