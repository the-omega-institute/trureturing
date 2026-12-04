/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Basis-direction loss controls minority occupancy and majority rounding in ternary fibers. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Rounding
import Mathlib.Data.Finset.SymmDiff

/-! Basis-direction loss controls minority occupancy and majority rounding in ternary fibers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven

open Finset Module
open scoped BigOperators symmDiff Classical

/-- One directed loss per indexed shift. -/
private def basisLoss {G : Type*} [Add G] [DecidableEq G] {k : ℕ} (B : Finset G)
    (v : Fin k → G) : ℕ :=
  ∑ i, (B.card - shiftCount B (v i))

/-- The standard axes of the ternary coordinate grid. -/
private def coordinateAxis {k : ℕ} (i : Fin k) : Ambient k := Pi.single i 1

private theorem basisLoss_map {G H : Type*} [Add G] [Add H] [DecidableEq G]
    [DecidableEq H] {k : ℕ} (e : G ≃+ H) (B : Finset G) (v : Fin k → G) :
    basisLoss (B.map e.toEquiv.toEmbedding) (fun i => e (v i)) = basisLoss B v := by
  unfold basisLoss
  simp only [Finset.card_map]
  exact sum_congr rfl fun i _ => congrArg (B.card - ·) (shiftCount_map e B (v i))

/-- Along shifts in the first factor, the losses add over all fibers. -/
private theorem basisLoss_eq_sum_fibers {M P W : Type*} [AddCommGroup M] [DecidableEq M]
    [AddCommGroup P] [Fintype P] [DecidableEq P] [AddCommGroup W] [Fintype W]
    {k : ℕ} (e : M ≃+ P × W) (B : Finset M)
    (v : Fin k → M) (u : Fin k → P) (he : ∀ i, e (v i) = (u i, 0)) :
    basisLoss B v = ∑ w, basisLoss (productFiber e B w) u := by
  unfold basisLoss
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [card_eq_sum_productFibers e B, shiftCount_eq_sum_productFibers e B (v i) (u i) (he i),
    sum_tsub_distrib _ (fun w _ => shiftCount_le_card (productFiber e B w) (u i))]

private def splitLast (k : ℕ) : Ambient (k + 1) ≃+ Ambient k × F where
  toFun x := (Fin.init x, x (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by simp
  map_add' _ _ := rfl

private theorem splitLast_castSucc {k : ℕ} (i : Fin k) :
    splitLast k (coordinateAxis i.castSucc) = (coordinateAxis i, 0) := by
  apply Prod.ext
  · funext j
    change coordinateAxis i.castSucc j.castSucc = coordinateAxis i j
    by_cases h : j = i <;> simp [coordinateAxis, h]
  · change coordinateAxis i.castSucc (Fin.last k) = 0
    simp [coordinateAxis, Ne.symm (Fin.castSucc_ne_last i)]

protected theorem splitLast_last (k : ℕ) :
    splitLast k (coordinateAxis (Fin.last k)) = (0, 1) := by
  apply Prod.ext
  · funext j
    change coordinateAxis (Fin.last k) j.castSucc = 0
    simp [coordinateAxis, Fin.castSucc_ne_last]
  · change coordinateAxis (Fin.last k) (Fin.last k) = 1
    simp [coordinateAxis]

private noncomputable abbrev coordinateSlice {k : ℕ} (B : Finset (Ambient (k + 1))) (z : F) :=
  productFiber (splitLast k) B z

private theorem slice_card_bound {k : ℕ} (B : Finset (Ambient (k + 1))) (z : F) :
    (coordinateSlice B z).card ≤ 3 ^ k := by
  simpa using card_le_univ (coordinateSlice B z)

private theorem lastAxis_loss_ge_spread {k : ℕ} (B : Finset (Ambient (k + 1))) :
    spread (coordinateSlice B 0).card (coordinateSlice B 1).card
      (coordinateSlice B 2).card ≤ B.card - shiftCount B (coordinateAxis (Fin.last k)) := by
  classical
  let e := splitLast k
  let v := coordinateAxis (Fin.last k)
  let S := coordinateSlice B
  have hfilter (z : F) :
      productFiber e (B.filter fun x => v + x ∈ B) z = S z ∩ S (1 + z) := by
    have he : e v = (0, 1) := splitLast_last k
    have hpre (x : Ambient k) : e.symm (x, 1 + z) = v + e.symm (x, z) := by
      apply e.injective
      simp [he]
    ext x
    simp [S, e, ← hpre]
  have hcount : shiftCount B v = ∑ z : F, (S z ∩ S (1 + z)).card := by
    unfold shiftCount
    rw [card_eq_sum_productFibers e]
    simp_rw [hfilter]
  have hcard : B.card = (S 0).card + (S 1).card + (S 2).card := by
    rw [card_eq_sum_productFibers e, ternary_sum]
  have hmin (X Y : Finset (Ambient k)) :
      (X ∩ Y).card ≤ min X.card Y.card :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have hbound : shiftCount B v ≤ min (S 0).card (S 1).card +
      min (S 1).card (S 2).card + min (S 2).card (S 0).card := by
    rw [hcount, ternary_sum, show (1 + 0 : F) = 1 by decide,
      show (1 + 1 : F) = 2 by decide, show (1 + 2 : F) = 0 by decide]
    exact Nat.add_le_add (Nat.add_le_add (hmin _ _) (hmin _ _)) (hmin _ _)
  change spread (S 0).card (S 1).card (S 2).card ≤ B.card - shiftCount B v
  unfold spread
  omega

/-- One recurrence step for a lower occupancy profile. The earlier axes split over
the three slices, and the last axis pays at least the spread in their sizes. -/
private theorem coordinateBasisLoss_step {k : ℕ} (p q : ℕ → ℕ)
    (hp : ∀ C : Finset (Ambient k), p C.card ≤ basisLoss C coordinateAxis)
    (hq : ∀ a b c : ℕ, a ≤ 3 ^ k → b ≤ 3 ^ k → c ≤ 3 ^ k →
      q (a + b + c) ≤ p a + p b + p c + spread a b c)
    (B : Finset (Ambient (k + 1))) :
    q B.card ≤ basisLoss B coordinateAxis := by
  let S := coordinateSlice B
  have hcard : B.card = (S 0).card + (S 1).card + (S 2).card := by
    rw [card_eq_sum_productFibers (splitLast k), ternary_sum]
  have hsum : basisLoss B (fun i : Fin k => coordinateAxis i.castSucc) =
      basisLoss (S 0) coordinateAxis + basisLoss (S 1) coordinateAxis +
        basisLoss (S 2) coordinateAxis := by
    rw [basisLoss_eq_sum_fibers (splitLast k) B _ coordinateAxis splitLast_castSucc, ternary_sum]
  have hq' : q ((S 0).card + (S 1).card + (S 2).card) ≤
      p (S 0).card + p (S 1).card + p (S 2).card + spread (S 0).card (S 1).card (S 2).card :=
    hq _ _ _ (slice_card_bound B 0) (slice_card_bound B 1) (slice_card_bound B 2)
  have hlast := lastAxis_loss_ge_spread B
  change spread (S 0).card (S 1).card (S 2).card ≤ _ at hlast
  have h₀ := hp (S 0)
  have h₁ := hp (S 1)
  have h₂ := hp (S 2)
  change q B.card ≤ ∑ i : Fin (k + 1), (B.card - shiftCount B (coordinateAxis i))
  rw [Fin.sum_univ_castSucc]
  conv_lhs => rw [hcard]
  change q ((S 0).card + (S 1).card + (S 2).card) ≤
    basisLoss B (fun i : Fin k => coordinateAxis i.castSucc) +
      (B.card - shiftCount B (coordinateAxis (Fin.last k)))
  rw [hsum]
  omega

private theorem coordinateBasisLoss_three (B : Finset (Ambient 3)) :
    independentTripleDeficit (B.card : ZMod 27) / 2 ≤ basisLoss B coordinateAxis := by
  let e := cubeCoordinates.toAddEquiv
  let C := B.map e.toEquiv.toEmbedding
  have he₀ : e (coordinateAxis 0) = cubeFirst := by decide
  have he₁ : e (coordinateAxis 1) = cubeSecond := by decide
  have he₂ : e (coordinateAxis 2) = cubeThird := by decide
  rw [← basisLoss_map e B coordinateAxis]
  simp only [basisLoss, Fin.sum_univ_three, he₀, he₁, he₂]
  change _ ≤ (C.card - shiftCount C cubeFirst) +
    (C.card - shiftCount C cubeSecond) + (C.card - shiftCount C cubeThird)
  have h := independent_triple_cube C
  have hc : C.card = B.card := card_map _
  rw [hc] at h
  have h₀ := shiftCount_le_card C cubeFirst
  have h₁ := shiftCount_le_card C cubeSecond
  have h₂ := shiftCount_le_card C cubeThird
  rw [hc] at h₀ h₁ h₂ ⊢
  omega

/-- The rank-three occupancy profile, with one loss per axis. -/
private def profileThree (m : ℕ) : ℕ := independentTripleDeficit (m : ZMod 27) / 2

/-- A lower profile for the rank-four grid at occupancies 0 through 81. -/
private def profileFour (m : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29,
    30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 36, 37, 37, 36, 38, 39, 39,
    40, 40, 39, 39, 38, 36, 37, 37, 36, 36, 35, 33, 32, 30, 27, 29, 30, 30, 31, 31,
    30, 30, 29, 27, 28, 28, 27, 27, 26, 24, 23, 21, 18, 18, 17, 15, 14, 12, 9, 7, 4, 0]
    : Array ℕ).getD m 0

/-- The required rank-five lower profile on minority occupancies. -/
private def profileFive (m : ℕ) : ℕ := if m ≤ 27 then 2 * m else if m ≤ 121 then 58 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem profileFour_step (a b c : Fin 28) :
    profileFour (a.val + b.val + c.val) ≤
      profileThree a.val + profileThree b.val + profileThree c.val +
        spread a.val b.val c.val := by
  fin_cases a <;> (revert b c; decide +kernel)

private def checkFiveRow (a : ℕ) : Bool :=
  (List.range 82).all fun b =>
    if a ≤ b then
      (List.range 82).all fun c =>
        if b ≤ c then
          decide (profileFive (a + b + c) ≤
            profileFour a + profileFour b + profileFour c + (c - a))
        else true
    else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkFiveRow_eq_true (a : Fin 82) : checkFiveRow a.val = true := by
  fin_cases a <;> decide +kernel

private theorem profileFive_step_ordered (a b c : ℕ) (ha : a ≤ 81) (hb : b ≤ 81)
    (hc : c ≤ 81) (hab : a ≤ b) (hbc : b ≤ c) :
    profileFive (a + b + c) ≤ profileFour a + profileFour b + profileFour c + (c - a) := by
  have ha' := checkFiveRow_eq_true ⟨a, by omega⟩
  unfold checkFiveRow at ha'
  have hb' := (List.all_eq_true.mp ha') b (List.mem_range.mpr (by omega))
  rw [ite_eq_left hab] at hb'
  have hc' := (List.all_eq_true.mp hb') c (List.mem_range.mpr (by omega))
  rw [ite_eq_left hbc] at hc'
  exact of_decide_eq_true hc'

private theorem profileFive_step (a b c : ℕ) (ha : a ≤ 81) (hb : b ≤ 81) (hc : c ≤ 81) :
    profileFive (a + b + c) ≤
      profileFour a + profileFour b + profileFour c + spread a b c := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · simpa [spread, hab, hbc, hab.trans hbc] using
        profileFive_step_ordered a b c ha hb hc hab hbc
    · rcases le_total a c with hac | hca
      · simpa [spread, hab, hac, hcb, add_comm, add_left_comm, add_assoc] using
          profileFive_step_ordered a c b ha hc hb hac hcb
      · simpa [spread, hab, hca, hca.trans hab, add_comm, add_left_comm, add_assoc] using
          profileFive_step_ordered c a b hc ha hb hca hab
  · rcases le_total a c with hac | hca
    · simpa [spread, hba, hac, hba.trans hac, add_comm, add_left_comm, add_assoc] using
        profileFive_step_ordered b a c hb ha hc hba hac
    · rcases le_total b c with hbc | hcb
      · simpa [spread, hba, hca, hbc, add_comm, add_left_comm, add_assoc] using
          profileFive_step_ordered b c a hb hc ha hbc hca
      · simpa [spread, hba, hcb, hcb.trans hba, add_comm, add_left_comm, add_assoc] using
          profileFive_step_ordered c b a hc hb ha hcb hba

/-- At occupancies between 28 and 40, rank four requires at least 30 losses. -/
private theorem profileFour_ge_thirty (m : ℕ) (h₁ : 28 ≤ m) (h₂ : m ≤ 40) :
    30 ≤ profileFour m := by
  interval_cases m <;> decide +kernel

/-- On small occupancies the rank-five profile charges two losses per point. -/
private theorem profileFive_eq_twice (m : ℕ) (hm : m ≤ 27) : profileFive m = 2 * m := by
  simp [profileFive, hm]

/-- At occupancies between 28 and 121 the rank-five profile charges 58 losses. -/
private theorem profileFive_eq_fiftyEight (m : ℕ) (h₁ : 28 ≤ m) (h₂ : m ≤ 121) :
    profileFive m = 58 := by
  simp [profileFive, show ¬ m ≤ 27 by omega, h₂]

/-- The rank-four profile bounds one loss per standard coordinate axis. -/
private theorem coordinateBasisLoss_four (B : Finset (Ambient 4)) :
    profileFour B.card ≤ basisLoss B coordinateAxis := by
  apply coordinateBasisLoss_step profileThree profileFour coordinateBasisLoss_three _ B
  intro a b c ha hb hc
  exact profileFour_step ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩

/-- The rank-five profile bounds one loss per standard coordinate axis. -/
private theorem coordinateBasisLoss_five (B : Finset (Ambient 5)) :
    profileFive B.card ≤ basisLoss B coordinateAxis :=
  coordinateBasisLoss_step profileFour profileFive coordinateBasisLoss_four profileFive_step B

/-- A fiber's minority occupancy is the size of the smaller of its two parts. -/
private def minority {P : Type*} [Fintype P] (C : Finset P) : ℕ :=
  min C.card (Fintype.card P - C.card)

private theorem minority_le_half {P : Type*} [Fintype P] (C : Finset P) :
    2 * minority C ≤ Fintype.card P := by
  have h := card_le_univ C
  unfold minority
  omega

private theorem basisLoss_compl {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (B : Finset G) (v : Fin k → G) :
    basisLoss Bᶜ v = basisLoss B v := by
  exact sum_congr rfl fun i _ => Twenty.loss_compl_general B (v i)

private theorem profile_minority_le {k : ℕ} (profile : ℕ → ℕ)
    (h : ∀ B : Finset (Ambient k), profile B.card ≤ basisLoss B coordinateAxis)
    (B : Finset (Ambient k)) :
    profile (minority B) ≤ basisLoss B coordinateAxis := by
  unfold minority
  rcases le_total B.card (Fintype.card (Ambient k) - B.card) with hle | hge
  · rw [min_eq_left hle]
    exact h B
  · rw [min_eq_right hge, ← card_compl B, ← basisLoss_compl B coordinateAxis]
    exact h Bᶜ

/-- A rank-four grid below 30 total basis losses has minority size at most 27. -/
private theorem rankFour_minority_le (B : Finset (Ambient 4))
    (hloss : basisLoss B coordinateAxis < 30) : minority B ≤ 27 := by
  have hhalf : 2 * minority B ≤ 81 := by simpa using minority_le_half B
  by_contra! h
  have h₄ := profileFour_ge_thirty (minority B) h (by omega)
  exact (not_le_of_gt hloss) (h₄.trans (profile_minority_le _ coordinateBasisLoss_four B))

/-- Below 58 losses, each rank-five minority point costs at least two basis losses. -/
private theorem rankFive_twice_minority_le (B : Finset (Ambient 5))
    (hloss : basisLoss B coordinateAxis < 58) : 2 * minority B ≤ basisLoss B coordinateAxis := by
  have hhalf : 2 * minority B ≤ 243 := by simpa using minority_le_half B
  have h₅ := profile_minority_le _ coordinateBasisLoss_five B
  by_cases h : minority B ≤ 27
  · rwa [profileFive_eq_twice _ h] at h₅
  · rw [profileFive_eq_fiftyEight _ (by omega) (by omega)] at h₅
    omega


private noncomputable local instance submoduleFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

section Fibers

variable {n : ℕ} (H : Submodule F (Ambient n))

noncomputable def coordinates : Ambient n ≃ₗ[F] H × (Submodule.exists_isCompl H).choose :=
  (Submodule.prodEquivOfIsCompl H _ (Submodule.exists_isCompl H).choose_spec).symm

theorem horizontal_of_mem (a : Ambient n) (ha : a ∈ H) :
    coordinates H a = ((⟨a, ha⟩ : H), 0) :=
  Submodule.prodEquivOfIsCompl_symm_apply_left H _ (Submodule.exists_isCompl H).choose_spec
    (⟨a, ha⟩ : H)

end Fibers

/-- Include exactly the cosets of the span that contain more occupied than unoccupied points. -/
noncomputable def majorityRound {n : ℕ} (H : Submodule F (Ambient n))
    (B : Finset (Ambient n)) : Finset (Ambient n) := by
  classical
  exact univ.filter fun x => Fintype.card H < 2 * (B.filter fun y => y - x ∈ H).card

section OccupancyBridge

variable {n d : ℕ} (B : Finset (Ambient n)) (f : Fin d → Ambient n)

local notation "H" => Submodule.span F (Set.range f)
local notation "W" => Exists.choose (Submodule.exists_isCompl H)
local notation "e" => LinearEquiv.toAddEquiv (coordinates H)

private abbrev basisDirection (i : Fin d) : H :=
  ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩

private noncomputable def fiberBasisLoss (w : ↥W) : ℕ :=
  basisLoss (productFiber e B w) (basisDirection f)

private theorem sum_fiberBasisLoss :
    (∑ w, fiberBasisLoss B f w) = ∑ i, (B.card - shiftCount B (f i)) :=
  (basisLoss_eq_sum_fibers e B f (basisDirection f)
    (fun i => horizontal_of_mem H _ (basisDirection f i).property)).symm

protected theorem card_filter_coset (x : Ambient n) :
    (B.filter fun y => y - x ∈ H).card = (productFiber e B (e x).2).card := by
  classical
  let j : H ↪ Ambient n :=
    ⟨fun p => (e).symm (p, (e x).2), fun _ _ h => congrArg Prod.fst ((e).symm.injective h)⟩
  have hcoset (y : Ambient n) : y - x ∈ H ↔ (e y).2 = (e x).2 := by
    have h : (e (y - x)).2 = 0 ↔ y - x ∈ H :=
      Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero H W
        (Submodule.exists_isCompl H).choose_spec
    simpa only [map_sub, Prod.snd_sub, sub_eq_zero] using h.symm
  have hMap : (productFiber e B (e x).2).map j = B.filter fun y => y - x ∈ H := by
    ext y
    rw [mem_filter, hcoset, mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(mem_productFiber e B _ _).mp hp, by simp [j]⟩
    · rintro ⟨hy, hw⟩
      have hj : j (e y).1 = y := by
        change (e).symm ((e y).1, (e x).2) = y
        rw [← hw, Prod.eta, (e).symm_apply_apply]
      exact ⟨(e y).1, (mem_productFiber e B _ _).mpr (hj.symm ▸ hy), hj⟩
  rw [← hMap, card_map]

private theorem mem_majorityRound_iff_fiber (x : Ambient n) :
    x ∈ majorityRound H B ↔
      Fintype.card H < 2 * (productFiber e B (e x).2).card := by
  simp only [majorityRound, mem_filter, mem_univ, true_and, card_filter_coset B f]

/-- Majority rounding changes the sum of the local minority occupancies. -/
private theorem majority_error_eq_sum_minority :
    (B ∆ majorityRound H B).card =
      ∑ w : ↥W, min (productFiber e B w).card (productFiber e B w)ᶜ.card := by
  classical
  rw [card_eq_sum_productFibers e]
  apply sum_congr rfl
  intro w _
  let C := productFiber e B w
  have hround (p : H) : (e).symm (p, w) ∈ majorityRound H B ↔ Fintype.card H < 2 * C.card := by
    simpa only [AddEquiv.apply_symm_apply, C] using
      mem_majorityRound_iff_fiber B f ((e).symm (p, w))
  have hcap := C.card_le_univ
  have hc : Cᶜ.card = Fintype.card H - C.card := card_compl C
  by_cases h : Fintype.card H < 2 * C.card
  · have he : productFiber e (B ∆ majorityRound H B) w = Cᶜ := by
      ext p
      simp only [C, mem_compl, mem_productFiber, mem_symmDiff, hround p, h]
      simp
    have hm : Cᶜ.card ≤ C.card := by rw [hc]; omega
    rw [he, min_eq_right hm]
  · have he : productFiber e (B ∆ majorityRound H B) w = C := by
      ext p
      simp only [C, mem_productFiber, mem_symmDiff, hround p, h]
      simp
    have hm : C.card ≤ Cᶜ.card := by rw [hc]; omega
    rw [he, min_eq_left hm]


private theorem majority_sdiff_fiber_sets (w : ↥W) :
    let C := majorityRound H B
    let D := productFiber e B w
    let X := productFiber e (B \ C) w
    let Y := productFiber e (C \ B) w
    (X = D ∧ Y = ∅ ∧ D.card ≤ Dᶜ.card) ∨ (X = ∅ ∧ Y = Dᶜ ∧ Dᶜ.card ≤ D.card) := by
  intro C D X Y
  have hround (p : H) : (e).symm (p, w) ∈ C ↔ Fintype.card H < 2 * D.card := by
    simpa only [AddEquiv.apply_symm_apply, C, D] using
      mem_majorityRound_iff_fiber B f ((e).symm (p, w))
  have hcard := card_compl D
  by_cases h : Fintype.card H < 2 * D.card
  · have hX : X = ∅ := by
      ext p
      simp only [X, mem_productFiber, mem_sdiff, hround p, h]
      simp
    have hY : Y = Dᶜ := by
      ext p
      simp only [Y, D, mem_productFiber, mem_sdiff, hround p, h]
      simp
    exact Or.inr ⟨hX, hY, by omega⟩
  · have hX : X = D := by
      ext p
      simp only [X, D, mem_productFiber, mem_sdiff, hround p, h]
      simp
    have hY : Y = ∅ := by
      ext p
      simp only [Y, mem_productFiber, mem_sdiff, hround p, h]
      simp
    exact Or.inl ⟨hX, hY, by omega⟩

/-- In each fiber, only one of the two edit sets can be nonempty. -/
private theorem majority_sdiff_fibers (w : ↥W) :
    let C := majorityRound H B
    let D := productFiber e B w
    let X := productFiber e (B \ C) w
    let Y := productFiber e (C \ B) w
    (X.card = min D.card Dᶜ.card ∧ Y.card = 0) ∨
      (X.card = 0 ∧ Y.card = min D.card Dᶜ.card) := by
  dsimp only
  rcases majority_sdiff_fiber_sets B f w with ⟨hX, hY, hmin⟩ | ⟨hX, hY, hmin⟩
  · exact Or.inl ⟨by rw [hX, min_eq_left hmin], by simp [hY]⟩
  · exact Or.inr ⟨by simp [hX], by rw [hY, min_eq_right hmin]⟩

end OccupancyBridge

private theorem spanFiber_transport_axis {n d : ℕ} (B : Finset (Ambient n))
    (f : Fin d → Ambient n) (hf : LinearIndependent F f)
    (w : (Submodule.exists_isCompl (Submodule.span F (Set.range f))).choose) :
    let H := Submodule.span F (Set.range f)
    let C := productFiber (coordinates H).toAddEquiv B w
    let D := C.map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding
    D.card = C.card ∧ Dᶜ.card = Cᶜ.card ∧
      ∀ i, D.card - shiftCount D (coordinateAxis i) =
        C.card - shiftCount C (basisDirection f i) := by
  let H := Submodule.span F (Set.range f)
  let C := productFiber (coordinates H).toAddEquiv B w
  let b : Module.Basis (Fin d) F H := Module.Basis.span hf
  let e : H ≃+ Ambient d := b.equivFun.toAddEquiv
  let D := C.map e.toEquiv.toEmbedding
  refine ⟨card_map _, ?_, ?_⟩
  · simp only [card_compl, D, card_map]
    rw [Fintype.card_congr e.toEquiv]
  · have haxis (i : Fin d) : e (basisDirection f i) = coordinateAxis i := by
      have hb : b i = basisDirection f i :=
        Subtype.ext (Module.Basis.coe_span_apply hf i)
      rw [← hb]
      change b.equivFun (b i) = Pi.single i 1
      rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single]
    intro i
    change D.card - shiftCount D (coordinateAxis i) = _
    rw [card_map, ← haxis i, shiftCount_map]

private theorem spanFiber_transport {n d : ℕ} (B : Finset (Ambient n))
    (f : Fin d → Ambient n) (hf : LinearIndependent F f)
    (w : (Submodule.exists_isCompl (Submodule.span F (Set.range f))).choose) :
    let H := Submodule.span F (Set.range f)
    let C := productFiber (coordinates H).toAddEquiv B w
    ∃ D : Finset (Ambient d),
      D.card = C.card ∧ Dᶜ.card = Cᶜ.card ∧
        basisLoss D coordinateAxis = fiberBasisLoss B f w := by
  intro H C
  let D := C.map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding
  obtain ⟨hcard, hcompl, haxis⟩ := spanFiber_transport_axis B f hf w
  exact ⟨D, hcard, hcompl, sum_congr rfl fun i _ => haxis i⟩

private theorem fiberBasisLoss_le {n d : ℕ} (B : Finset (Ambient n))
    (f : Fin d → Ambient n) (w : (Submodule.exists_isCompl (Submodule.span F (Set.range f))).choose) :
    fiberBasisLoss B f w ≤ ∑ i, (B.card - shiftCount B (f i)) := by
  rw [← sum_fiberBasisLoss]
  exact single_le_sum (f := fiberBasisLoss B f) (fun _ _ => Nat.zero_le _) (mem_univ w)

/-- Each rank-four fiber has at most 27 minority points under the given loss budget. -/
theorem rankFour_fiber_occupancy {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
    (hf : LinearIndependent F f) (hcost : (∑ i, (B.card - shiftCount B (f i))) ≤ 27) :
    let H := Submodule.span F (Set.range f)
    ∀ w, let C := productFiber (coordinates H).toAddEquiv B w
         C.card ≤ 27 ∨ Cᶜ.card ≤ 27 := by
  intro H w C
  obtain ⟨D, hcard, hcompl, hloss⟩ := spanFiber_transport B f hf w
  have hlocal := (fiberBasisLoss_le B f w).trans hcost
  have h := rankFour_minority_le D (by rw [hloss]; omega)
  rw [minority, ← card_compl, hcard, hcompl] at h
  exact min_le_iff.mp h

/-- With at most 42 losses, rounding rank-five cosets changes at most 21 points. -/
theorem rankFive_rounding_error {n : ℕ} (B : Finset (Ambient n)) (f : Fin 5 → Ambient n)
    (hf : LinearIndependent F f) (hcost : (∑ i, (B.card - shiftCount B (f i))) ≤ 42) :
    (B ∆ majorityRound (Submodule.span F (Set.range f)) B).card ≤ 21 := by
  rw [majority_error_eq_sum_minority B f]
  have hlocal (w : (Submodule.exists_isCompl (Submodule.span F (Set.range f))).choose) :
      let C := productFiber (coordinates (Submodule.span F (Set.range f))).toAddEquiv B w
      2 * min C.card Cᶜ.card ≤ fiberBasisLoss B f w := by
    dsimp only
    obtain ⟨D, hcard, hcompl, hloss⟩ := spanFiber_transport B f hf w
    have hbudget := (fiberBasisLoss_le B f w).trans hcost
    have h := rankFive_twice_minority_le D (by rw [hloss]; omega)
    rwa [minority, ← card_compl, hcard, hcompl, hloss] at h
  have h := sum_le_sum (s := univ) fun w _ => hlocal w
  rw [← mul_sum, sum_fiberBasisLoss] at h
  omega


/-- Under the budget of 20, each minority occupancy costs at least twice its size. -/
private theorem rankFour_low_loss_fiber {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (hcost : (∑ i, (B.card - shiftCount B (f i))) ≤ 20)
    (w : (Submodule.exists_isCompl (Submodule.span F (Set.range f))).choose) :
    let D := productFiber (coordinates (Submodule.span F (Set.range f))).toAddEquiv B w
    let m := min D.card Dᶜ.card
    2 * m ≤ fiberBasisLoss B f w ∧ profileFour m ≤ fiberBasisLoss B f w := by
  dsimp only
  obtain ⟨D, hcard, hcompl, hloss⟩ := spanFiber_transport B f hf w
  have hbudget := (fiberBasisLoss_le B f w).trans hcost
  have hprofile := profile_minority_le _ coordinateBasisLoss_four D
  have hhalf : 2 * minority D ≤ 81 := by simpa using minority_le_half D
  have hm : minority D ≤ 9 := by
    by_contra! hm
    have hlarge : 20 < profileFour (minority D) := by
      generalize minority D = m at *
      have hm' : m ≤ 40 := by omega
      interval_cases m <;> decide
    omega
  have hsmall : 2 * minority D ≤ profileFour (minority D) := by
    generalize minority D = m at hm ⊢
    interval_cases m <;> decide
  have h := And.intro (hsmall.trans hprofile) hprofile
  rwa [minority, ← card_compl, hcard, hcompl, hloss] at h

/-- With at most 20 losses, rounding rank-four cosets changes at most ten points. -/
theorem rankFour_rounding_error {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
    (hf : LinearIndependent F f) (hcost : (∑ i, (B.card - shiftCount B (f i))) ≤ 20) :
    (B ∆ majorityRound (Submodule.span F (Set.range f)) B).card ≤ 10 := by
  rw [majority_error_eq_sum_minority B f]
  have h := sum_le_sum (s := univ) fun w _ => (rankFour_low_loss_fiber B f hf hcost w).1
  rw [← mul_sum, sum_fiberBasisLoss] at h
  omega

private theorem profileFour_add_le (a b : ℕ) (hab : a + b ≤ 56) :
    profileFour (a + b) ≤ profileFour a + profileFour b := by
  have h : ∀ i j : Fin 57, i.val + j.val ≤ 56 →
      profileFour (i.val + j.val) ≤ profileFour i.val + profileFour j.val := by
    decide +kernel
  exact h ⟨a, by omega⟩ ⟨b, by omega⟩ hab

private theorem occupancyProfile_sum_le {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (profile : ℕ → ℕ) {budget : ℕ} (hzero : profile 0 = 0)
    (hadd : ∀ a b, a + b ≤ budget → profile (a + b) ≤ profile a + profile b)
    (hm : (∑ i ∈ s, m i) ≤ budget) :
    profile (∑ i ∈ s, m i) ≤ ∑ i ∈ s, profile (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert a s ha ih =>
      rw [sum_insert ha] at hm ⊢
      rw [sum_insert ha]
      calc
        _ ≤ profile (m a) + profile (∑ i ∈ s, m i) := hadd _ _ hm
        _ ≤ _ := Nat.add_le_add_left (ih (by omega)) _

private theorem profileFour_sum_le {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hm : (∑ i ∈ s, m i) ≤ 56) :
    profileFour (∑ i ∈ s, m i) ≤ ∑ i ∈ s, profileFour (m i) :=
  occupancyProfile_sum_le s m profileFour (by decide) profileFour_add_le hm

/-- In each fiber, one edit sign carries the minority occupancy and the other is
empty. Their total occupancy is at most forty, and the original basis losses
bound the profile charges both in each fiber and in aggregate. -/
theorem rankFour_edit_fiber_profile {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    let x := fun w => (productFiber e (B \ C) w).card
    let y := fun w => (productFiber e (C \ B) w).card
    (∀ w,
      let D := productFiber e B w
      let m := min D.card Dᶜ.card
      ((x w = m ∧ y w = 0) ∨ (x w = 0 ∧ y w = m)) ∧
      x w + y w ≤ 40 ∧
      profileFour (x w) + profileFour (y w) ≤
        ∑ i, (D.card - shiftCount D (⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩ : H))) ∧
    (∑ w, profileFour (x w)) + (∑ w, profileFour (y w)) ≤
      ∑ i, (B.card - shiftCount B (f i)) := by
  intro H C e x y
  have hlocal (w : (Submodule.exists_isCompl H).choose) :
      let D := productFiber e B w
      let m := min D.card Dᶜ.card
      ((x w = m ∧ y w = 0) ∨ (x w = 0 ∧ y w = m)) ∧
      x w + y w ≤ 40 ∧
      profileFour (x w) + profileFour (y w) ≤ fiberBasisLoss B f w := by
    intro D m
    obtain ⟨T, hcard, hcompl, hloss⟩ := spanFiber_transport B f hf w
    have hhalf : 2 * minority T ≤ 81 := by simpa using minority_le_half T
    have h := profile_minority_le _ coordinateBasisLoss_four T
    rw [minority, ← card_compl, hcard, hcompl] at hhalf
    rw [minority, ← card_compl, hcard, hcompl, hloss] at h
    change 2 * m ≤ 81 at hhalf
    change profileFour m ≤ fiberBasisLoss B f w at h
    have hz : profileFour 0 = 0 := by decide
    rcases majority_sdiff_fibers B f w with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · change x w = m at h₁
      change y w = 0 at h₂
      exact ⟨Or.inl ⟨h₁, h₂⟩, by omega, by simpa only [h₁, h₂, hz, add_zero] using h⟩
    · change x w = 0 at h₁
      change y w = m at h₂
      exact ⟨Or.inr ⟨h₁, h₂⟩, by omega, by simpa only [h₁, h₂, hz, zero_add] using h⟩
  refine ⟨hlocal, ?_⟩
  rw [← sum_add_distrib, ← sum_fiberBasisLoss B f]
  exact sum_le_sum fun w _ => (hlocal w).2.2

private theorem occupancyProfile_sdiff_le {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f) (profile : ℕ → ℕ) {budget : ℕ}
    (hsum : ∀ {ι : Type} (s : Finset ι) (m : ι → ℕ), (∑ i ∈ s, m i) ≤ budget →
      profile (∑ i ∈ s, m i) ≤ ∑ i ∈ s, profile (m i))
    (hminority : ∀ m ≤ 40, profile m ≤ profileFour m) :
    let C := majorityRound (Submodule.span F (Set.range f)) B
    (B \ C).card + (C \ B).card ≤ budget →
    profile (B \ C).card + profile (C \ B).card ≤
      ∑ i, (B.card - shiftCount B (f i)) := by
  intro C hedits
  have hzero : profile 0 = 0 := by
    have h := hsum (∅ : Finset Unit) (fun _ => 0) (by simp)
    simpa only [sum_empty, Nat.le_zero] using h
  let H := Submodule.span F (Set.range f)
  let e := (coordinates H).toAddEquiv
  have hX := card_eq_sum_productFibers e (B \ C)
  have hY := card_eq_sum_productFibers e (C \ B)
  have hprofileX := hsum univ (fun w => (productFiber e (B \ C) w).card) (by rw [← hX]; omega)
  have hprofileY := hsum univ (fun w => (productFiber e (C \ B) w).card) (by rw [← hY]; omega)
  rw [hX, hY]
  refine (Nat.add_le_add hprofileX hprofileY).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum fun w _ => ?_).trans_eq (sum_fiberBasisLoss B f)
  obtain ⟨D, hcard, hcompl, hloss⟩ := spanFiber_transport B f hf w
  have hhalf : 2 * minority D ≤ 81 := by simpa using minority_le_half D
  have h := (hminority (minority D) (by omega)).trans
    (profile_minority_le _ coordinateBasisLoss_four D)
  rw [minority, ← card_compl, hcard, hcompl, hloss] at h
  dsimp only [e, H, C]
  rcases majority_sdiff_fibers B f w with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa only [h₁, h₂, hzero, add_zero] using h
  · simpa only [h₁, h₂, hzero, zero_add] using h

private theorem profileFour_sdiff_le {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
    (hf : LinearIndependent F f) :
    let C := majorityRound (Submodule.span F (Set.range f)) B
    (B \ C).card + (C \ B).card ≤ 56 →
    profileFour (B \ C).card + profileFour (C \ B).card ≤
      ∑ i, (B.card - shiftCount B (f i)) :=
  occupancyProfile_sdiff_le B f hf profileFour profileFour_sum_le
    (fun _ _ => le_rfl)

private theorem rankFour_rounded_card {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
    (hf : LinearIndependent F f) :
    let H := Submodule.span F (Set.range f)
    Nat.card H = 81 ∧ 81 ∣ (majorityRound H B).card := by
  intro H
  have hcard : Nat.card H = 81 := by
    rw [Nat.card_congr (Module.Basis.span hf).equivFun.toEquiv, Nat.card_eq_fintype_card]
    simp
  refine ⟨hcard, ?_⟩
  rw [← hcard]
  change Nat.card H.toAddSubgroup ∣ _
  apply Rounding.card_dvd_of_stabilized H.toAddSubgroup
  intro h hh x
  have hz : ((coordinates (Submodule.span F (Set.range f))).toAddEquiv h).2 = 0 :=
    congrArg Prod.snd (horizontal_of_mem H h hh)
  rw [mem_majorityRound_iff_fiber B f, mem_majorityRound_iff_fiber B f, map_add,
    Prod.snd_add, hz, zero_add]

private theorem rankFour_minority_le_basisLoss (B : Finset (Ambient 4)) :
    minority B ≤ basisLoss B coordinateAxis := by
  have hhalf : 2 * minority B ≤ 81 := by simpa using minority_le_half B
  refine (show minority B ≤ profileFour (minority B) from ?_).trans
    (profile_minority_le _ coordinateBasisLoss_four B)
  generalize minority B = m at hhalf ⊢
  have hm : m ≤ 40 := by omega
  interval_cases m <;> decide +kernel

/-- Majority rounding along four independent shifts changes at most their total loss.
The rounded set has size divisible by the size of their 81-point span. -/
theorem rankFour_majority_rounding_le_basis_loss {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    Nat.card H = 81 ∧ 81 ∣ C.card ∧
      (B ∆ C).card ≤ ∑ i, (B.card - shiftCount B (f i)) := by
  intro H C
  obtain ⟨hH, hC⟩ := rankFour_rounded_card B f hf
  refine ⟨hH, hC, ?_⟩
  rw [majority_error_eq_sum_minority B f, ← sum_fiberBasisLoss B f]
  apply sum_le_sum
  intro w _
  obtain ⟨D, hcard, hcompl, hloss⟩ := spanFiber_transport B f hf w
  have h := rankFour_minority_le_basisLoss D
  rwa [minority, ← card_compl, hcard, hcompl, hloss] at h

private theorem profileFour_one_sided (m : ℕ) (hm : m ≤ 2)
    (h : profileFour (m + 6) + profileFour m ≤ 20) : m = 0 := by
  by_contra! hne
  have hpos : 1 ≤ m := by omega
  interval_cases m <;> exact (by decide : ¬ _ ) h

/-- For residues 6 and 75, rank-four majority rounding makes six edits of the indicated sign. -/
theorem rankFour_majority_rounding {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
    (hf : LinearIndependent F f) (hcost : (∑ i, (B.card - shiftCount B (f i))) ≤ 20)
    (hres : B.card % 81 = 6 ∨ B.card % 81 = 75) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    Nat.card H = 81 ∧ 81 ∣ C.card ∧
      ((B.card % 81 = 6 ∧ (B \ C).card = 6 ∧ (C \ B).card = 0) ∨
       (B.card % 81 = 75 ∧ (B \ C).card = 0 ∧ (C \ B).card = 6)) := by
  intro H C
  obtain ⟨hcard, hdvd⟩ := rankFour_rounded_card B f hf
  refine ⟨hcard, hdvd, ?_⟩
  have hmod : C.card % 81 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hX := card_sdiff_add_card_inter B C
  have hY := card_sdiff_add_card_inter C B
  rw [inter_comm C B] at hY
  have herr := rankFour_rounding_error B f hf hcost
  change (B ∆ C).card ≤ 10 at herr
  have hdisj : Disjoint (B \ C) (C \ B) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hdisj] at herr
  have hedits : (B \ C).card + (C \ B).card ≤ 56 := by omega
  have hprofile := (profileFour_sdiff_le B f hf hedits).trans hcost
  change profileFour (B \ C).card + profileFour (C \ B).card ≤ 20 at hprofile
  rcases hres with h6 | h75
  · have hdiff : (B \ C).card = (C \ B).card + 6 := by omega
    rw [hdiff] at hprofile
    have hzero := profileFour_one_sided _ (by omega) hprofile
    exact Or.inl ⟨h6, by omega, hzero⟩
  · have hdiff : (C \ B).card = (B \ C).card + 6 := by omega
    rw [hdiff, add_comm] at hprofile
    have hzero := profileFour_one_sided _ (by omega) hprofile
    exact Or.inr ⟨h75, hzero, by omega⟩

private theorem profileFour_edit_cap {q y : ℕ} (hlo : 13 ≤ q) (hhi : q ≤ 15)
    (hedits : y + q + y ≤ 4 * (q - 1))
    (hprofile : profileFour (y + q) + profileFour y ≤ 4 * (q - 1)) :
    y + q ≤ (if q = 13 then 21 else if q = 14 then 24 else 28) := by
  have h : ∀ (i : Fin 3) (j : Fin 22),
      let q := i.val + 13
      j.val + q + j.val ≤ 4 * (q - 1) →
      profileFour (j.val + q) + profileFour j.val ≤ 4 * (q - 1) →
      j.val + q ≤ (if q = 13 then 21 else if q = 14 then 24 else 28) := by
    decide +kernel
  let i : Fin 3 := ⟨q - 13, by omega⟩
  have hi : i.val + 13 = q := by dsimp [i]; omega
  have h' := h i ⟨y, by omega⟩
  dsimp only at h'
  rw [hi] at h'
  exact h' hedits hprofile

/-- When the total basis loss is at most four times the residue distance minus four, both
majority edit counts are bounded by 21, 24 and 28 at distances 13, 14 and 15, respectively. -/
theorem rankFour_majority_rounding_edit_cap {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f) {q : ℕ}
    (hlo : 13 ≤ q) (hhi : q ≤ 15) (hq : q = min (B.card % 81) (81 - B.card % 81))
    (hcost : (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1)) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    max (B \ C).card (C \ B).card ≤ (if q = 13 then 21 else if q = 14 then 24 else 28) := by
  intro H C
  obtain ⟨_, hdiv, hround⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  have hmod : C.card % 81 = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have herr : (B ∆ C).card ≤ 4 * (q - 1) := hround.trans hcost
  have hdisj : Disjoint (B \ C) (C \ B) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hdisj] at herr
  have hedits : (B \ C).card + (C \ B).card ≤ 56 := by omega
  have hprofile := (profileFour_sdiff_le B f hf hedits).trans hcost
  change profileFour (B \ C).card + profileFour (C \ B).card ≤ 4 * (q - 1) at hprofile
  have hX := card_sdiff_add_card_inter B C
  have hY := card_sdiff_add_card_inter C B
  rw [inter_comm C B] at hY
  have hres : B.card % 81 = q ∨ B.card % 81 = 81 - q := by omega
  rcases hres with hr | hr
  · have hdiff : (B \ C).card = (C \ B).card + q := by omega
    rw [max_eq_left (by omega), hdiff]
    rw [hdiff] at herr hprofile
    exact profileFour_edit_cap hlo hhi herr hprofile
  · have hdiff : (C \ B).card = (B \ C).card + q := by omega
    rw [max_eq_right (by omega), hdiff]
    rw [hdiff, add_comm] at herr hprofile
    exact profileFour_edit_cap hlo hhi herr hprofile

/-- The subadditive closure of the minority profile on totals through 64.
Each part of a partition is the minority occupancy of a single coset and is at most 40. -/
private def refinedMinorityProfile (m : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29,
    30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 36, 37, 37, 36, 38, 39, 39,
    40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 58, 57, 57, 56, 54, 57, 59, 60, 62, 63,
    63, 64, 64, 63, 65] : Array ℕ).getD m 0

private theorem refinedMinorityProfile_eq (m : ℕ) (hm : m ≤ 40) :
    refinedMinorityProfile m = profileFour m := by
  have h : ∀ i : Fin 41, refinedMinorityProfile i.val = profileFour i.val := by decide +kernel
  exact h ⟨m, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates the 65-by-65 table of bounded arguments.
private theorem refinedMinorityProfile_add_le (a b : ℕ) (hab : a + b ≤ 64) :
    refinedMinorityProfile (a + b) ≤ refinedMinorityProfile a + refinedMinorityProfile b := by
  have h : ∀ i j : Fin 65, i.val + j.val ≤ 64 →
      refinedMinorityProfile (i.val + j.val) ≤
        refinedMinorityProfile i.val + refinedMinorityProfile j.val := by
    decide +kernel
  exact h ⟨a, by omega⟩ ⟨b, by omega⟩ hab

private theorem refinedMinorityProfile_edit_sizes {q y : ℕ} (hlo : 16 ≤ q) (hhi : q ≤ 17) :
    (y + q + y ≤ 4 * (q - 1) ∧
      refinedMinorityProfile (y + q) + refinedMinorityProfile y ≤ 4 * (q - 1)) ↔
      (if q = 16 then y ≤ 14 else y ≤ 16 ∨ y = 18) := by
  by_cases hy : y < 25
  · have h : ∀ (i : Fin 2) (j : Fin 25),
      let q := i.val + 16
      (j.val + q + j.val ≤ 4 * (q - 1) ∧
        refinedMinorityProfile (j.val + q) + refinedMinorityProfile j.val ≤ 4 * (q - 1)) ↔
        (if q = 16 then j.val ≤ 14 else j.val ≤ 16 ∨ j.val = 18) := by
      decide +kernel
    let i : Fin 2 := ⟨q - 16, by omega⟩
    have hi : i.val + 16 = q := by dsimp [i]; omega
    have h' := h i ⟨y, hy⟩
    dsimp only at h'
    rwa [hi] at h'
  · split <;> omega

/-- At residue distance 16 or 17, the remainder determines the larger edit set.
The smaller count is at most 14 at distance 16, and at most 16 or exactly 18 at distance 17. -/
theorem rankFour_majority_rounding_sixteen_to_seventeen {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f) {q : ℕ}
    (hlo : 16 ≤ q) (hhi : q ≤ 17) (hq : q = min (B.card % 81) (81 - B.card % 81))
    (hcost : (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1)) :
    let r := B.card % 81
    let C := majorityRound (Submodule.span F (Set.range f)) B
    let x := max (B \ C).card (C \ B).card
    let y := min (B \ C).card (C \ B).card
    x = y + q ∧ (if q = 16 then y ≤ 14 else y ≤ 16 ∨ y = 18) ∧
      ((r = q ∧ (B \ C).card = (C \ B).card + q) ∨
       (r = 81 - q ∧ (C \ B).card = (B \ C).card + q)) := by
  intro r C x y
  obtain ⟨_, hdiv, hround⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  have hmod : C.card % 81 = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have herr : (B ∆ C).card ≤ 4 * (q - 1) := hround.trans hcost
  have hdisj : Disjoint (B \ C) (C \ B) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hdisj] at herr
  have hedits : (B \ C).card + (C \ B).card ≤ 64 := by omega
  have hprofile := (occupancyProfile_sdiff_le B f hf refinedMinorityProfile
    (fun s m => occupancyProfile_sum_le s m refinedMinorityProfile (by decide)
      refinedMinorityProfile_add_le)
    (fun m hm => (refinedMinorityProfile_eq m hm).le) hedits).trans hcost
  have hX := card_sdiff_add_card_inter B C
  have hY := card_sdiff_add_card_inter C B
  rw [inter_comm C B] at hY
  have hsum : x + y = (B \ C).card + (C \ B).card := by dsimp [x, y]; omega
  have hcostXY : refinedMinorityProfile x + refinedMinorityProfile y ≤ 4 * (q - 1) := by
    dsimp only [x, y]
    by_cases h : (B \ C).card ≤ (C \ B).card
    · simpa only [max_eq_right h, min_eq_left h, add_comm] using hprofile
    · simpa only [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h)),
        min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))] using hprofile
  have hres : B.card % 81 = q ∨ B.card % 81 = 81 - q := by omega
  have hdiff : x = y + q ∨ x = y + (81 - q) := by
    dsimp only [x, y]
    omega
  have hexact : x = y + q := by
    rcases hdiff with h | h
    · exact h
    · have hx : x = 64 := by omega
      rw [hx, show refinedMinorityProfile 64 = 65 by decide +kernel] at hcostXY
      omega
  have hsizes := (refinedMinorityProfile_edit_sizes hlo hhi (y := y)).mp
    ⟨by omega, by rwa [← hexact]⟩
  refine ⟨hexact, hsizes, ?_⟩
  change (B.card % 81 = q ∧ _) ∨ (B.card % 81 = 81 - q ∧ _)
  dsimp only [x, y] at hexact
  rcases hres with hr | hr
  · exact Or.inl ⟨hr, by omega⟩
  · exact Or.inr ⟨hr, by omega⟩

namespace FiberOccupancy

-- Export names for the existing declarations while retaining their kernel identities.
export TwentyFourToTwentySeven
  (basisLoss coordinateAxis coordinateSlice splitLast splitLast_castSucc
   basisLoss_eq_sum_fibers lastAxis_loss_ge_spread slice_card_bound profileThree profileFour
   coordinateBasisLoss_three coordinateBasisLoss_four basisDirection sum_fiberBasisLoss
   majority_sdiff_fibers majority_sdiff_fiber_sets spanFiber_transport_axis
   mem_majorityRound_iff_fiber majority_error_eq_sum_minority)

end FiberOccupancy

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
