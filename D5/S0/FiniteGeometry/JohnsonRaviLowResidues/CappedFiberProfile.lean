/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A per-axis loss cap strengthens the rank-four minority occupancy profile. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.OddUpperBounds

/-! A rank-four occupancy bound from slices perpendicular to a largest-loss axis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open scoped BigOperators Classical

/-- The lower profile for at most forty points and at most 21 loss on each axis. -/
def cappedProfile (z : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29,
    30, 30, 33, 35, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40]
    : Array ℕ).getD z 0

private def sliceBound (a b c : ℕ) : ℕ :=
  let Q := profileThree a + profileThree b + profileThree c
  max (profileFour (a + b + c)) (max (Q + spread a b c) ((4 * Q + 2) / 3))

-- Each row enumerates just the sorted triples satisfying the size and spread bounds.
private def sliceRow (a : ℕ) : Bool :=
  (List.range (min 27 ((40 - a) / 2) + 1 - a)).all fun i =>
    let b := a + i
    (List.range (min 27 (min (a + 21) (40 - a - b)) + 1 - b)).all fun j =>
      let c := b + j
      decide (cappedProfile (a + b + c) ≤ sliceBound a b c)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Check the bounded rows with kernel reduction.
private theorem sliceRow_true (a : Fin 14) : sliceRow a.val = true := by
  revert a
  decide +kernel

private theorem slice_certificate_ordered {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 27) (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ 21) :
    cappedProfile (a + b + c) ≤ sliceBound a b c := by
  have hca : c - a ≤ 21 := by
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
    (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ 21) :
    cappedProfile (a + b + c) ≤ sliceBound a b c := by
  have permute (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 27)
      (ht : x + y + z = a + b + c) (hs : spread x y z = spread a b c)
      (hp : profileThree x + profileThree y + profileThree z =
        profileThree a + profileThree b + profileThree c) :
      cappedProfile (a + b + c) ≤ sliceBound a b c := by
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

private theorem cappedProfile_le_of_last_largest (B : Finset (Ambient 4)) (hsize : B.card ≤ 40)
    (hcap : spread (coordinateSlice B 0).card (coordinateSlice B 1).card
      (coordinateSlice B 2).card ≤ 21)
    (hmax : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i) ≤
      B.card - shiftCount B (coordinateAxis (Fin.last 3))) :
    cappedProfile B.card ≤ basisLoss B coordinateAxis := by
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

private def axisToLast (i : Fin 4) : Ambient 4 ≃+ Ambient 4 :=
  let p := Equiv.swap (Fin.last 3) i
  { toFun := fun x j => x (p j)
    invFun := fun x j => x (p.symm j)
    left_inv := fun x => funext fun j => by simp
    right_inv := fun x => funext fun j => by simp
    map_add' := fun _ _ => rfl }

private def axisLoss (B : Finset (Ambient 4)) (i : Fin 4) : ℕ :=
  B.card - shiftCount B (coordinateAxis i)

private noncomputable def lastSpread (B : Finset (Ambient 4)) : ℕ :=
  spread (coordinateSlice B 0).card (coordinateSlice B 1).card (coordinateSlice B 2).card

/-- The fixed profile needs a spread bound along one largest-loss axis
only at occupancies where it improves the rank-four profile. -/
def cappedSliceCondition (B : Finset (Ambient 4)) : Prop :=
  profileFour B.card = cappedProfile B.card ∨
    ∃ i : Fin 4, (∀ j, axisLoss B j ≤ axisLoss B i) ∧
      lastSpread (B.map (axisToLast i).toEquiv.toEmbedding) ≤ 21

private theorem axisLoss_move (B : Finset (Ambient 4)) (i j : Fin 4) :
    axisLoss (B.map (axisToLast i).toEquiv.toEmbedding) j =
      axisLoss B (Equiv.swap (Fin.last 3) i j) := by
  let p := Equiv.swap (Fin.last 3) i
  let e := axisToLast i
  have haxis (j : Fin 4) : e (coordinateAxis (p j)) = coordinateAxis j := by
    funext k
    change coordinateAxis (p j) (p k) = coordinateAxis j k
    by_cases h : k = j
    · subst k
      simp [coordinateAxis]
    · simp [coordinateAxis, h]
  unfold axisLoss
  change _ = B.card - shiftCount B (coordinateAxis (p j))
  rw [card_map, ← haxis, shiftCount_map]

private theorem cappedSliceCondition_of_axisLoss (B : Finset (Ambient 4))
    (hcap : ∀ i, axisLoss B i ≤ 21) : cappedSliceCondition B := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ
    (univ_nonempty : (univ : Finset (Fin 4)).Nonempty) (axisLoss B)
  refine Or.inr ⟨i, fun j => hi ▸ le_sup (f := axisLoss B) (mem_univ j), ?_⟩
  exact (lastAxis_loss_ge_spread _).trans (by rw [← axisLoss, axisLoss_move]; exact hcap _)

private theorem cappedProfile_le (B : Finset (Ambient 4)) (hsize : B.card ≤ 40)
    (hcap : cappedSliceCondition B) : cappedProfile B.card ≤ basisLoss B coordinateAxis := by
  rcases hcap with h | ⟨i, hmax, hspread⟩
  · rw [← h]
    exact coordinateBasisLoss_four B
  let T := B.map (axisToLast i).toEquiv.toEmbedding
  have hcard : T.card = B.card := card_map _
  have h := cappedProfile_le_of_last_largest T (hcard ▸ hsize) hspread
    (fun j => by
      change axisLoss T j ≤ axisLoss T (Fin.last 3)
      rw [axisLoss_move, axisLoss_move, Equiv.swap_apply_left]
      exact hmax _)
  rw [hcard] at h
  refine h.trans_eq ?_
  change (∑ j, axisLoss T j) = ∑ j, axisLoss B j
  simp only [T, axisLoss_move]
  exact Equiv.sum_comp (Equiv.swap (Fin.last 3) i) (axisLoss B)

private noncomputable local instance submoduleFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

/-- The directional decomposition and profile charges for a proposed rounding. -/
def CappedEditFiberLaw {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
    (hf : LinearIndependent F f) (C : Finset (Ambient n)) : Prop :=
    let H := Submodule.span F (Set.range f)
    let e := (coordinates H).toAddEquiv
    let X := fun w => productFiber e (B \ C) w
    let Y := fun w => productFiber e (C \ B) w
    let loss := fun (D : Finset H) i => D.card - shiftCount D (basisDirection f i)
    let localCap := fun (D : Finset H) =>
      cappedSliceCondition (D.map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding)
    (∀ i, B.card - shiftCount B (f i) = ∑ w, (loss (X w) i + loss (Y w) i)) ∧
    (∀ w,
      let D := productFiber e B w
      let m := min D.card Dᶜ.card
      ((X w).card = m ∧ (Y w).card = 0 ∨ (X w).card = 0 ∧ (Y w).card = m) ∧
      (X w).card + (Y w).card ≤ 40 ∧
      (∀ i, loss D i = loss (X w) i + loss (Y w) i) ∧
      (localCap (X w) → localCap (Y w) →
        cappedProfile (X w).card + cappedProfile (Y w).card ≤ ∑ i, loss D i)) ∧
    ((∀ i, B.card - shiftCount B (f i) ≤ 21) →
      (∑ w, cappedProfile (X w).card) + (∑ w, cappedProfile (Y w).card) ≤
        ∑ i, (B.card - shiftCount B (f i)))

/-- Majority edits preserve each directional loss over the two signs and the fibers.
Each fiber pays its own charge when its occupied edit slices satisfy the local spread
condition. An ambient cap of 21 on each direction suffices for the total charge. -/
theorem capped_edit_fiber_profile {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    CappedEditFiberLaw B f hf C := by
  intro H C
  unfold CappedEditFiberLaw
  intro H' e X Y loss localCap
  have hfiber (E : Finset (Ambient n)) (i : Fin 4) :
      (∑ w, loss (productFiber e E w) i) = E.card - shiftCount E (f i) := by
    change (∑ w, ((productFiber e E w).card -
      shiftCount (productFiber e E w) (basisDirection f i))) = _
    conv_rhs =>
      rw [card_eq_sum_productFibers e E,
        shiftCount_eq_sum_productFibers e E (f i) (basisDirection f i)
          (horizontal_of_mem H _ (basisDirection f i).property)]
    exact sum_tsub_distrib _ (fun w _ => shiftCount_le_card (productFiber e E w) _)
  have hsplit (i : Fin 4) :
      B.card - shiftCount B (f i) = ∑ w, (loss (X w) i + loss (Y w) i) := by
    rw [sum_add_distrib, hfiber, hfiber]
    exact Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C (f i)
      (majority_stable H B _ (basisDirection f i).property)
  have hlocal (w) (i : Fin 4) :
      loss (productFiber e B w) i = loss (X w) i + loss (Y w) i := by
    rcases majority_sdiff_fiber_sets B f w with ⟨hX, hY, _⟩ | ⟨hX, hY, _⟩
    · change X w = _ at hX
      change Y w = ∅ at hY
      rw [hX, hY]
      rfl
    · change X w = ∅ at hX
      change Y w = _ at hY
      rw [hX, hY]
      change _ = 0 + ((productFiber e B w)ᶜ.card - shiftCount (productFiber e B w)ᶜ _)
      rw [zero_add, Twenty.loss_compl_general]
  have hprev (w) := (rankFour_edit_fiber_profile B f hf).1 w
  have hcharge (E : Finset (Ambient n)) (w)
      (hsize : (productFiber e E w).card ≤ 40) (hcap : localCap (productFiber e E w)) :
      cappedProfile (productFiber e E w).card ≤ ∑ i, loss (productFiber e E w) i := by
    let T := (productFiber e E w).map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding
    obtain ⟨hcard, _, haxis⟩ := spanFiber_transport_axis E f hf w
    change T.card = _ at hcard
    have h := cappedProfile_le T (hcard ▸ hsize) hcap
    rw [hcard] at h
    exact h.trans_eq (sum_congr rfl fun i _ => haxis i)
  have hprofile (w) (hx : localCap (X w)) (hy : localCap (Y w)) :
      cappedProfile (X w).card + cappedProfile (Y w).card ≤ ∑ i, loss (productFiber e B w) i := by
    have hm : (X w).card + (Y w).card ≤ 40 := (hprev w).2.1
    have hX := hcharge (B \ C) w (by change (X w).card ≤ 40; omega) hx
    have hY := hcharge (C \ B) w (by change (Y w).card ≤ 40; omega) hy
    rw [show (∑ i, loss (productFiber e B w) i) =
      (∑ i, loss (X w) i) + ∑ i, loss (Y w) i by simp only [hlocal, sum_add_distrib]]
    exact Nat.add_le_add hX hY
  refine ⟨hsplit, fun w => ⟨(hprev w).1, (hprev w).2.1, hlocal w, hprofile w⟩, ?_⟩
  · intro hbasis
    have hcap (E : Finset (Ambient n)) (w)
        (hE : ∀ i, loss (productFiber e E w) i ≤ B.card - shiftCount B (f i)) :
        localCap (productFiber e E w) := by
      apply cappedSliceCondition_of_axisLoss
      intro i
      exact ((spanFiber_transport_axis E f hf w).2.2 i).trans_le ((hE i).trans (hbasis i))
    have hpart (w) (i : Fin 4) : loss (X w) i + loss (Y w) i ≤ B.card - shiftCount B (f i) :=
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)).trans_eq (hsplit i).symm
    rw [← sum_add_distrib, ← sum_fiberBasisLoss B f]
    exact sum_le_sum fun w _ =>
      hprofile w
        (hcap (B \ C) w (fun i => (Nat.le_add_right _ _).trans (hpart w i)))
        (hcap (C \ B) w (fun i => (Nat.le_add_left _ _).trans (hpart w i)))

namespace CappedAxes

export LowResidues (axisToLast axisLoss axisLoss_move submoduleFintype)

end CappedAxes

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
