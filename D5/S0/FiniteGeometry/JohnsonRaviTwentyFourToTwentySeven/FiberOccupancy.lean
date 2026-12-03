/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Basis-direction loss controls minority occupancy and majority rounding in ternary fibers. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyLocalGeometry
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

private theorem splitLast_last (k : ℕ) :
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

private theorem card_filter_coset (x : Ambient n) :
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
    simp only [majorityRound, mem_filter, mem_univ, true_and, card_filter_coset B f,
      AddEquiv.apply_symm_apply, C]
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

end OccupancyBridge

private theorem spanFiber_transport {n d : ℕ} (B : Finset (Ambient n))
    (f : Fin d → Ambient n) (hf : LinearIndependent F f)
    (w : (Submodule.exists_isCompl (Submodule.span F (Set.range f))).choose) :
    let H := Submodule.span F (Set.range f)
    let C := productFiber (coordinates H).toAddEquiv B w
    ∃ D : Finset (Ambient d),
      D.card = C.card ∧ Dᶜ.card = Cᶜ.card ∧
        basisLoss D coordinateAxis = fiberBasisLoss B f w := by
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
    have h := basisLoss_map e C (basisDirection f)
    have hfun : (fun i => e (basisDirection f i)) = coordinateAxis := funext haxis
    rw [hfun] at h
    exact h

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

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
