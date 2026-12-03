/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A per-axis loss cap strengthens the rank-four minority occupancy profile. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy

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
    (hcap : B.card - shiftCount B (coordinateAxis (Fin.last 3)) ≤ 21)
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
    (slice_card_bound B 2) (hcard ▸ hsize) (hspread.trans hcap)
  apply hcert.trans
  change max _ (max (Q + spread') ((4 * Q + 2) / 3)) ≤ D
  exact max_le hp (max_le (by omega) (by omega))

private theorem cappedProfile_le (B : Finset (Ambient 4)) (hsize : B.card ≤ 40)
    (hcap : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i) ≤ 21) :
    cappedProfile B.card ≤ basisLoss B coordinateAxis := by
  let loss := fun i : Fin 4 => B.card - shiftCount B (coordinateAxis i)
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ
    (univ_nonempty : (univ : Finset (Fin 4)).Nonempty) loss
  have hmax (j : Fin 4) : loss j ≤ loss i := hi ▸ le_sup (f := loss) (mem_univ j)
  let p := Equiv.swap (Fin.last 3) i
  let e : Ambient 4 ≃+ Ambient 4 :=
    { toFun := fun x j => x (p j)
      invFun := fun x j => x (p.symm j)
      left_inv := fun x => funext fun j => by simp
      right_inv := fun x => funext fun j => by simp
      map_add' := fun _ _ => rfl }
  have haxis (j : Fin 4) : e (coordinateAxis (p j)) = coordinateAxis j := by
    funext k
    by_cases h : k = j
    · subst k
      simp [e, coordinateAxis]
    · simp [e, coordinateAxis, h]
  let T := B.map e.toEquiv.toEmbedding
  have hcard : T.card = B.card := card_map _
  have hT (j : Fin 4) : T.card - shiftCount T (coordinateAxis j) = loss (p j) := by
    rw [hcard, ← haxis, shiftCount_map]
  have hlast : p (Fin.last 3) = i := Equiv.swap_apply_left _ _
  have h := cappedProfile_le_of_last_largest T (hcard ▸ hsize)
    (by rw [hT, hlast]; exact hcap i)
    (fun j => by rw [hT, hT, hlast]; exact hmax (p j))
  rw [hcard] at h
  refine h.trans_eq ?_
  simp only [basisLoss, hT]
  exact Equiv.sum_comp p loss

private noncomputable local instance submoduleFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

private theorem spanFiber_transport_axis {n d : ℕ} (B : Finset (Ambient n))
    (f : Fin d → Ambient n) (hf : LinearIndependent F f)
    (w : (Submodule.exists_isCompl (Submodule.span F (Set.range f))).choose) :
    let H := Submodule.span F (Set.range f)
    let C := productFiber (coordinates H).toAddEquiv B w
    ∃ D : Finset (Ambient d),
      D.card = C.card ∧ Dᶜ.card = Cᶜ.card ∧
        ∀ i, D.card - shiftCount D (coordinateAxis i) =
          C.card - shiftCount C (basisDirection f i) := by
  let H := Submodule.span F (Set.range f)
  let C := productFiber (coordinates H).toAddEquiv B w
  let b : Module.Basis (Fin d) F H := Module.Basis.span hf
  let e : H ≃+ Ambient d := b.equivFun.toAddEquiv
  let D := C.map e.toEquiv.toEmbedding
  refine ⟨D, card_map _, ?_, ?_⟩
  · simp only [card_compl, D, card_map]
    rw [Fintype.card_congr e.toEquiv]
  · have haxis (i : Fin d) : e (basisDirection f i) = coordinateAxis i := by
      have hb : b i = basisDirection f i :=
        Subtype.ext (Module.Basis.coe_span_apply hf i)
      rw [← hb]
      change b.equivFun (b i) = Pi.single i 1
      rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single]
    intro i
    rw [card_map, ← haxis i, shiftCount_map]

/-- Each basis shift fixes the rounded set. Its ambient loss caps the same
direction's loss on every edit fiber, and all fiber charges fit the basis budget. -/
theorem capped_edit_fiber_profile {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ 21) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    let x := fun w => (productFiber e (B \ C) w).card
    let y := fun w => (productFiber e (C \ B) w).card
    (∀ w, x w + y w ≤ 40) ∧
    (∑ w, cappedProfile (x w)) + (∑ w, cappedProfile (y w)) ≤
      ∑ i, (B.card - shiftCount B (f i)) := by
  intro H C e x y
  let X := B \ C
  let Y := C \ B
  have hsplit (i : Fin 4) :
      B.card - shiftCount B (f i) =
        (X.card - shiftCount X (f i)) + (Y.card - shiftCount Y (f i)) := by
    apply Rounding.loss_eq_loss_sdiff_add_loss_sdiff
    intro z
    have hz := congrArg Prod.snd (horizontal_of_mem H (f i) (basisDirection f i).property)
    change (e (f i)).2 = 0 at hz
    change f i + z ∈ majorityRound H B ↔ z ∈ majorityRound H B
    rw [mem_majorityRound_iff_fiber B f, mem_majorityRound_iff_fiber B f]
    change _ < 2 * (productFiber e B (e (f i + z)).2).card ↔
      _ < 2 * (productFiber e B (e z).2).card
    rw [map_add, Prod.snd_add, hz, zero_add]
  have hcap (w) : x w + y w ≤ 40 := (rankFour_edit_fiber_profile B f hf).1 w |>.2.1
  have hcharge (E : Finset (Ambient n)) (hE : ∀ i, E.card - shiftCount E (f i) ≤ 21)
      (hsize : ∀ w, (productFiber e E w).card ≤ 40) :
      (∑ w, cappedProfile (productFiber e E w).card) ≤ ∑ i, (E.card - shiftCount E (f i)) := by
    rw [← sum_fiberBasisLoss E f]
    refine sum_le_sum fun w _ => ?_
    let U := productFiber e E w
    obtain ⟨T, hcard, _, haxis⟩ := spanFiber_transport_axis E f hf w
    have haxisCap (i : Fin 4) : U.card - shiftCount U (basisDirection f i) ≤ 21 := by
      have hsum :
          (∑ v, ((productFiber e E v).card -
            shiftCount (productFiber e E v) (basisDirection f i))) =
              E.card - shiftCount E (f i) := by
        conv_rhs =>
          rw [card_eq_sum_productFibers e E,
            shiftCount_eq_sum_productFibers e E (f i) (basisDirection f i)
              (horizontal_of_mem H _ (basisDirection f i).property)]
        exact sum_tsub_distrib _ (fun v _ => shiftCount_le_card (productFiber e E v) _)
      exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)).trans (hsum ▸ hE i)
    have h := cappedProfile_le T (hcard ▸ hsize w) (fun i => (haxis i).symm ▸ haxisCap i)
    rw [hcard] at h
    exact h.trans_eq (sum_congr rfl fun i _ => haxis i)
  have hX := hcharge X (fun i => by have := hsplit i; have := hbasis i; omega)
    (fun w => le_trans (Nat.le_add_right _ _) (hcap w))
  have hY := hcharge Y (fun i => by have := hsplit i; have := hbasis i; omega)
    (fun w => le_trans (Nat.le_add_left _ _) (hcap w))
  refine ⟨hcap, (Nat.add_le_add hX hY).trans_eq ?_⟩
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => (hsplit i).symm

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
