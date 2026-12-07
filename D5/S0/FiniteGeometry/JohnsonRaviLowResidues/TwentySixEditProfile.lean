/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixEditProfile
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixEditProfile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixLoss.low_loss26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixEditProfile.cap25Cost
   digest: Strong cap-twenty-five charge for rank-four majority edits. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open Endpoint QuotientLoss WeightedBasis WrappedFibers CappedAxes
open scoped BigOperators symmDiff Classical

attribute [local instance] submoduleFintype

def cap25Cost (z : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 30, 30, 33, 35, 34, 36, 37, 35, 36, 36, 38, 38, 36, 38, 39, 39, 40] : Array ℕ).getD z 0

private def sliceBound (a b c : ℕ) : ℕ :=
  let Q := profileThree a + profileThree b + profileThree c
  max (profileFour (a + b + c)) (max (Q + spread a b c) ((4 * Q + 2) / 3))

-- Each row enumerates just the sorted triples satisfying the size and spread bounds.
private def sliceRow (a : ℕ) : Bool :=
  (List.range (min 27 ((40 - a) / 2) + 1 - a)).all fun i =>
    let b := a + i
    (List.range (min 27 (min (a + 25) (40 - a - b)) + 1 - b)).all fun j =>
      let c := b + j
      decide (cap25Cost (a + b + c) ≤ sliceBound a b c)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Check the bounded rows with kernel reduction.
private theorem sliceRow_true (a : Fin 14) :
    sliceRow a.val = true := by
  revert a
  decide +kernel

private theorem slice_certificate_ordered {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 27) (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ 25) :
    cap25Cost (a + b + c) ≤ sliceBound a b c := by
  have hca : c - a ≤ 25 := by
    simpa [spread, max_eq_right hab, max_eq_right hbc, min_eq_left hab, min_eq_left hbc]
      using hspread
  have h := sliceRow_true ⟨a, by omega⟩
  simp only [sliceRow] at h
  have hb := List.all_eq_true.mp h (b - a) (List.mem_range.mpr (by omega))
  rw [show a + (b - a) = b by omega] at hb
  have hc' := List.all_eq_true.mp hb (c - b) (List.mem_range.mpr (by omega))
  rw [show b + (c - b) = c by omega] at hc'
  exact of_decide_eq_true hc'

private theorem slice_certificate {a b c : ℕ} (ha : a ≤ 27) (hb : b ≤ 27) (hc : c ≤ 27)
    (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ 25) :
    cap25Cost (a + b + c) ≤ sliceBound a b c := by
  have permute (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 27)
      (ht : x + y + z = a + b + c) (hs : spread x y z = spread a b c)
      (hp : profileThree x + profileThree y + profileThree z =
        profileThree a + profileThree b + profileThree c) :
      cap25Cost (a + b + c) ≤ sliceBound a b c := by
    have h := slice_certificate_ordered hxy hyz hz (ht ▸ hsize) (hs ▸ hspread)
    unfold sliceBound at h ⊢
    simpa only [ht, hs, hp] using h
  rcases (show (a ≤ b ∧ b ≤ c) ∨ (a ≤ c ∧ c ≤ b) ∨ (b ≤ a ∧ a ≤ c) ∨
    (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) ∨ (c ≤ b ∧ b ≤ a) by omega) with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact slice_certificate_ordered h₁ h₂ hc hsize hspread
  · apply permute a c b h₁ h₂ hb
    all_goals (try unfold spread); ac_rfl
  · apply permute b a c h₁ h₂ hc
    all_goals (try unfold spread); ac_rfl
  · apply permute b c a h₁ h₂ ha
    all_goals (try unfold spread); ac_rfl
  · apply permute c a b h₁ h₂ hb
    all_goals (try unfold spread); ac_rfl
  · apply permute c b a h₁ h₂ ha
    all_goals (try unfold spread); ac_rfl

private theorem cap25Cost_le_of_last_largest (B : Finset (Ambient 4)) (hsize : B.card ≤ 40)
    (hcap : spread (coordinateSlice B 0).card (coordinateSlice B 1).card
      (coordinateSlice B 2).card ≤ 25)
    (hmax : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i) ≤
      B.card - shiftCount B (coordinateAxis (Fin.last 3))) :
    cap25Cost B.card ≤ basisLoss B coordinateAxis := by
  let S := coordinateSlice B
  let Q := profileThree (S 0).card + profileThree (S 1).card + profileThree (S 2).card
  let spread' := spread (S 0).card (S 1).card (S 2).card
  let D := basisLoss B coordinateAxis
  let ell := B.card - shiftCount B (coordinateAxis (Fin.last 3))
  have hcard : B.card = (S 0).card + (S 1).card + (S 2).card := by
    rw [card_eq_sum_productFibers (splitLast 3), ternary_sum]
  have hspread : spread' ≤ ell := lastAxis_loss_ge_spread B
  have hQ : Q + ell ≤ D := by
    have hpieces :
        basisLoss B (fun i : Fin 3 => coordinateAxis i.castSucc) =
          basisLoss (S 0) coordinateAxis + basisLoss (S 1) coordinateAxis +
            basisLoss (S 2) coordinateAxis := by
      rw [basisLoss_eq_sum_fibers (splitLast 3) B _ coordinateAxis splitLast_castSucc, ternary_sum]
    have hsplit : D = basisLoss B (fun i : Fin 3 => coordinateAxis i.castSucc) + ell :=
      Fin.sum_univ_castSucc _
    have h₀ : profileThree (S 0).card ≤ basisLoss (S 0) coordinateAxis :=
      coordinateBasisLoss_three (S 0)
    have h₁ : profileThree (S 1).card ≤ basisLoss (S 1) coordinateAxis :=
      coordinateBasisLoss_three (S 1)
    have h₂ : profileThree (S 2).card ≤ basisLoss (S 2) coordinateAxis :=
      coordinateBasisLoss_three (S 2)
    rw [hsplit, hpieces]
    dsimp only [Q]
    omega
  have hD : D ≤ 4 * ell := by
    calc
      D ≤ ∑ _ : Fin 4, ell := sum_le_sum fun i _ => hmax i
      _ = _ := by simp
  have hp := coordinateBasisLoss_four B
  rw [hcard] at hp ⊢
  have hcert := slice_certificate (slice_card_bound B 0) (slice_card_bound B 1)
    (slice_card_bound B 2) (hcard ▸ hsize) hcap
  apply hcert.trans
  change max _ (max (Q + spread') ((4 * Q + 2) / 3)) ≤ D
  exact max_le hp (max_le (by omega) (by omega))

private theorem cap25Cost_le_basisLoss (B : Finset (Ambient 4))
    (hsize : B.card ≤ 40)
    (hcap : ∀ i, axisLoss B i ≤ 25) : cap25Cost B.card ≤ basisLoss B coordinateAxis := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ
    (univ_nonempty : (univ : Finset (Fin 4)).Nonempty) (axisLoss B)
  let T := B.map (axisToLast i).toEquiv.toEmbedding
  have hcard : T.card = B.card := card_map _
  have hlast : axisLoss T (Fin.last 3) = axisLoss B i := by rw [axisLoss_move, Equiv.swap_apply_left]
  have hspread := (lastAxis_loss_ge_spread T).trans (hlast.symm ▸ hcap i)
  have h := cap25Cost_le_of_last_largest T (hcard ▸ hsize) hspread
    (fun j => by
      change axisLoss T j ≤ axisLoss T (Fin.last 3)
      rw [axisLoss_move, hlast, ← hi]
      exact le_sup (mem_univ _))
  rw [hcard] at h
  refine h.trans_eq ?_
  change (∑ j, axisLoss T j) = ∑ j, axisLoss B j
  simp only [T, axisLoss_move]
  exact Equiv.sum_comp (Equiv.swap (Fin.last 3) i) (axisLoss B)

/-- The cap-specific charges for the two majority edits add within the original
basis loss, using the predecessor's directional decomposition. -/
theorem cap25_edit_budget {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ 25) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∑ w, cap25Cost (productFiber e (B \ C) w).card) +
      (∑ w, cap25Cost (productFiber e (C \ B) w).card) ≤
      ∑ i, (B.card - shiftCount B (f i)) := by
  intro H C e
  let X := fun w => productFiber e (B \ C) w
  let Y := fun w => productFiber e (C \ B) w
  let loss := fun (D : Finset H) i => D.card - shiftCount D (basisDirection f i)
  have hprev := capped_edit_fiber_profile B f hf
  have hsplit (i : Fin 4) :
      B.card - shiftCount B (f i) = ∑ w, (loss (X w) i + loss (Y w) i) := hprev.1 i
  have hpart (w) (i : Fin 4) : loss (X w) i + loss (Y w) i ≤ B.card - shiftCount B (f i) :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)).trans_eq (hsplit i).symm
  have charge (E : Finset (Ambient n)) (w) (hsize : (productFiber e E w).card ≤ 40)
      (hcap : ∀ i, loss (productFiber e E w) i ≤ 25) :
      cap25Cost (productFiber e E w).card ≤ ∑ i, loss (productFiber e E w) i := by
    let T := (productFiber e E w).map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding
    have hcard : T.card = (productFiber e E w).card := card_map _
    have haxis := (spanFiber_transport_axis E f hf w).2.2
    have h := cap25Cost_le_basisLoss T (hcard ▸ hsize)
      (fun i => (haxis i).trans_le (hcap i))
    rw [hcard] at h
    exact h.trans_eq (sum_congr rfl fun i _ => haxis i)
  have hsize (w) : (X w).card + (Y w).card ≤ 40 := (hprev.2.1 w).2.1
  change (∑ w, cap25Cost (X w).card) + (∑ w, cap25Cost (Y w).card) ≤ _
  have hsum := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun i _ => hsplit i)
  rw [← sum_add_distrib, hsum, sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add
    (charge (B \ C) w (by have := hsize w; change (X w).card ≤ 40; omega)
      (fun i => (Nat.le_add_right _ _).trans ((hpart w i).trans (hbasis i))))
    (charge (C \ B) w (by have := hsize w; change (Y w).card ≤ 40; omega)
      (fun i => (Nat.le_add_left _ _).trans ((hpart w i).trans (hbasis i))))

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit
