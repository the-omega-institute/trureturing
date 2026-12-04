/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Occupancy charges and the finite wrapped partition bound at distance twenty-four. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourRank

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open CappedAxes WrappedFibers
open scoped BigOperators Classical

private def capCosts : Array (Array ℕ) :=
  #[
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31,
      32, 35, 36, 36, 38, 38, 36, 39, 40, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31,
      32, 35, 36, 36, 38, 38, 36, 39, 40, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31,
      32, 35, 36, 36, 37, 38, 36, 39, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31,
      32, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31,
      32, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31,
      32, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30,
      32, 35, 35, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30,
      30, 33, 35, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30,
      30, 31, 34, 36, 36, 37, 36, 38, 39, 39, 39, 40, 39, 39, 38, 36, 38, 39, 39, 40],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30,
      30, 31, 31, 34, 36, 35, 36, 38, 38, 39, 39, 38, 39, 39, 38, 36, 38, 39, 39, 40]
  ]

def capCost (cap z : ℕ) : ℕ := ((capCosts.getD (cap - 14) #[]).getD z 0)

private def sliceBound (a b c : ℕ) : ℕ :=
  let Q := profileThree a + profileThree b + profileThree c
  max (profileFour (a + b + c)) (max (Q + spread a b c) ((4 * Q + 2) / 3))

-- Each row enumerates just the sorted triples satisfying the size and spread bounds.
private def sliceRow (cap a : ℕ) : Bool :=
  (List.range (min 27 ((40 - a) / 2) + 1 - a)).all fun i =>
    let b := a + i
    (List.range (min 27 (min (a + cap) (40 - a - b)) + 1 - b)).all fun j =>
      let c := b + j
      decide (capCost cap (a + b + c) ≤ sliceBound a b c)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Check the bounded rows with kernel reduction.
private theorem sliceRow_true (c : Fin 10) (a : Fin 14) :
    sliceRow (14 + c.val) a.val = true := by
  fin_cases c <;> (revert a; decide +kernel)

private theorem slice_certificate_ordered {cap a b c : ℕ} (hlo : 14 ≤ cap) (hhi : cap ≤ 23) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 27) (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ cap) :
    capCost cap (a + b + c) ≤ sliceBound a b c := by
  have hca : c - a ≤ cap := by
    simpa [spread, max_eq_right hab, max_eq_right hbc, min_eq_left hab, min_eq_left hbc]
      using hspread
  have h := sliceRow_true ⟨cap - 14, by omega⟩ ⟨a, by omega⟩
  dsimp only at h
  rw [show 14 + (cap - 14) = cap by omega] at h
  simp only [sliceRow] at h
  have hb := List.all_eq_true.mp h (b - a) (List.mem_range.mpr (by omega))
  rw [show a + (b - a) = b by omega] at hb
  have hc' := List.all_eq_true.mp hb (c - b) (List.mem_range.mpr (by omega))
  rw [show b + (c - b) = c by omega] at hc'
  exact of_decide_eq_true hc'

private theorem slice_certificate {cap a b c : ℕ} (hlo : 14 ≤ cap) (hhi : cap ≤ 23) (ha : a ≤ 27) (hb : b ≤ 27) (hc : c ≤ 27)
    (hsize : a + b + c ≤ 40) (hspread : spread a b c ≤ cap) :
    capCost cap (a + b + c) ≤ sliceBound a b c := by
  have permute (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 27)
      (ht : x + y + z = a + b + c) (hs : spread x y z = spread a b c)
      (hp : profileThree x + profileThree y + profileThree z =
        profileThree a + profileThree b + profileThree c) :
      capCost cap (a + b + c) ≤ sliceBound a b c := by
    have h := slice_certificate_ordered hlo hhi hxy hyz hz (ht ▸ hsize) (hs ▸ hspread)
    unfold sliceBound at h ⊢
    simpa only [ht, hs, hp] using h
  rcases (show (a ≤ b ∧ b ≤ c) ∨ (a ≤ c ∧ c ≤ b) ∨ (b ≤ a ∧ a ≤ c) ∨
    (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) ∨ (c ≤ b ∧ b ≤ a) by omega) with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact slice_certificate_ordered hlo hhi h₁ h₂ hc hsize hspread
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

private theorem capCost_le_of_last_largest (B : Finset (Ambient 4)) (cap : ℕ) (hlo : 14 ≤ cap) (hhi : cap ≤ 23) (hsize : B.card ≤ 40)
    (hcap : spread (coordinateSlice B 0).card (coordinateSlice B 1).card
      (coordinateSlice B 2).card ≤ cap)
    (hmax : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i) ≤
      B.card - shiftCount B (coordinateAxis (Fin.last 3))) :
    capCost cap B.card ≤ basisLoss B coordinateAxis := by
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
  have hcert := slice_certificate hlo hhi (slice_card_bound B 0) (slice_card_bound B 1)
    (slice_card_bound B 2) (hcard ▸ hsize) hcap
  apply hcert.trans
  change max _ (max (Q + spread') ((4 * Q + 2) / 3)) ≤ D
  exact max_le hp (max_le (by omega) (by omega))

private theorem capCost_le_basisLoss_in_range (B : Finset (Ambient 4)) (cap : ℕ)
    (hlo : 14 ≤ cap) (hhi : cap ≤ 23) (hsize : B.card ≤ 40)
    (hcap : ∀ i, axisLoss B i ≤ cap) : capCost cap B.card ≤ basisLoss B coordinateAxis := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ
    (univ_nonempty : (univ : Finset (Fin 4)).Nonempty) (axisLoss B)
  let T := B.map (axisToLast i).toEquiv.toEmbedding
  have hcard : T.card = B.card := card_map _
  have hlast : axisLoss T (Fin.last 3) = axisLoss B i := by rw [axisLoss_move, Equiv.swap_apply_left]
  have hspread := (lastAxis_loss_ge_spread T).trans (hlast.symm ▸ hcap i)
  have h := capCost_le_of_last_largest T cap hlo hhi (hcard ▸ hsize) hspread
    (fun j => by
      change axisLoss T j ≤ axisLoss T (Fin.last 3)
      rw [axisLoss_move, hlast, ← hi]
      exact le_sup (mem_univ _))
  rw [hcard] at h
  refine h.trans_eq ?_
  change (∑ j, axisLoss T j) = ∑ j, axisLoss B j
  simp only [T, axisLoss_move]
  exact Equiv.sum_comp (Equiv.swap (Fin.last 3) i) (axisLoss B)

private theorem capCost_eq_zero {cap : ℕ} (hcap : 24 ≤ cap) (z : ℕ) : capCost cap z = 0 := by
  have houtside : capCosts.size ≤ cap - 14 := by
    change 10 ≤ cap - 14
    omega
  simp [capCost, Array.getElem?_eq_none houtside]

private theorem capCost_le_basisLoss (B : Finset (Ambient 4)) (cap : ℕ) (hsize : B.card ≤ 40)
    (hcap : ∀ i, axisLoss B i ≤ cap) : capCost cap B.card ≤ basisLoss B coordinateAxis := by
  by_cases hlo : cap ≤ 14
  · have hrow : capCost cap B.card = capCost 14 B.card := by
      simp [capCost, Nat.sub_eq_zero_of_le hlo]
    rw [hrow]
    exact capCost_le_basisLoss_in_range B 14 le_rfl (by decide) hsize
      (fun i => (hcap i).trans hlo)
  by_cases hhi : cap ≤ 23
  · exact capCost_le_basisLoss_in_range B cap (by omega) hhi hsize hcap
  · rw [capCost_eq_zero (by omega)]
    exact Nat.zero_le _

attribute [local instance] submoduleFintype

/-- The cap-specific charges for the two majority edits add within the original
basis loss, using the predecessor's directional decomposition. -/
theorem cap_edit_budget {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (cap : ℕ)
    (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ cap) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∑ w, capCost cap (productFiber e (B \ C) w).card) +
      (∑ w, capCost cap (productFiber e (C \ B) w).card) ≤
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
      (hcap : ∀ i, loss (productFiber e E w) i ≤ cap) :
      capCost cap (productFiber e E w).card ≤ ∑ i, loss (productFiber e E w) i := by
    let T := (productFiber e E w).map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding
    have hcard : T.card = (productFiber e E w).card := card_map _
    have haxis := (spanFiber_transport_axis E f hf w).2.2
    have h := capCost_le_basisLoss T cap (hcard ▸ hsize)
      (fun i => (haxis i).trans_le (hcap i))
    rw [hcard] at h
    exact h.trans_eq (sum_congr rfl fun i _ => haxis i)
  have hsize (w) : (X w).card + (Y w).card ≤ 40 := (hprev.2.1 w).2.1
  change (∑ w, capCost cap (X w).card) + (∑ w, capCost cap (Y w).card) ≤ _
  have hsum := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun i _ => hsplit i)
  rw [← sum_add_distrib, hsum, sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add
    (charge (B \ C) w (by have := hsize w; change (X w).card ≤ 40; omega)
      (fun i => (Nat.le_add_right _ _).trans ((hpart w i).trans (hbasis i))))
    (charge (C \ B) w (by have := hsize w; change (Y w).card ≤ 40; omega)
      (fun i => (Nat.le_add_left _ _).trans ((hpart w i).trans (hbasis i))))

def partitionCost (c : ℕ) (xs : List ℕ) : ℕ := (xs.map (capCost c)).sum

def topSpread (xs : List ℕ) : ℕ := xs[0]?.getD 0 - xs[2]?.getD 0

private theorem occupancy_le_cost_check (c : Fin 10) (z : Fin 41) :
    z.val ≤ capCost (14 + c.val) z.val := by
  revert c z
  decide +kernel

private theorem occupancy_le_cost {c z : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 23) (hz : z ≤ 40) :
    z ≤ capCost c z := by
  have h := occupancy_le_cost_check ⟨c - 14, by omega⟩ ⟨z, by omega⟩
  dsimp only at h
  rwa [show 14 + (c - 14) = c by omega] at h

private theorem partition_mass_le_cost {c : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 23) (xs : List ℕ)
    (hx : ∀ z ∈ xs, z ≤ 40) : xs.sum ≤ partitionCost c xs := by
  induction xs with
  | nil => simp [partitionCost]
  | cons z zs ih =>
    exact Nat.add_le_add (occupancy_le_cost hlo hhi (hx z (by simp)))
      (ih fun w hw => hx w (by simp [hw]))

namespace WrappedPartitions

/-- Enumerate sorted positive partitions by a decreasing occupancy cap.
The mass cost test prunes every branch that exceeds the remaining budget. -/
def partitions (cost : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, mass, _, _ => if mass = 0 then [[]] else []
  | fuel + 1, mass, budget, top =>
    if mass = 0 then [[]]
    else if mass > budget then []
    else (List.range (min top mass)).flatMap fun k =>
      let z := k + 1
      if cost z + (mass - z) ≤ budget then
        (partitions cost fuel (mass - z) (budget - cost z) z).map (z :: ·)
      else []

/-- Every bounded descending positive partition under a cost dominating mass is generated. -/
theorem partitions_complete {cost : ℕ → ℕ} {fuel budget top : ℕ}
    (xs : List ℕ) (hcost_le : ∀ z ∈ xs, z ≤ cost z)
    (hx : ∀ z ∈ xs, 0 < z ∧ z ≤ top)
    (hs : xs.Pairwise (fun a b => b ≤ a))
    (hf : xs.sum ≤ fuel) (hb : (xs.map cost).sum ≤ budget) :
    xs ∈ partitions cost fuel xs.sum budget top := by
  have sum_le_cost (ys : List ℕ) (hy : ∀ z ∈ ys, z ≤ cost z) : ys.sum ≤ (ys.map cost).sum := by
    induction ys with
    | nil => simp
    | cons z zs ih =>
      exact Nat.add_le_add (hy z (by simp)) (ih fun w hw => hy w (by simp [hw]))
  induction xs generalizing fuel budget top with
  | nil =>
    cases fuel <;> simp [partitions]
  | cons z zs ih =>
    have hz := hx z (by simp)
    have hmass := sum_le_cost (z :: zs) hcost_le
    have hcost_tail (w) (hw : w ∈ zs) := hcost_le w (List.mem_cons_of_mem z hw)
    have htail := sum_le_cost zs hcost_tail
    have hsum : (z :: zs).sum = z + zs.sum := by simp
    have hcost : ((z :: zs).map cost).sum = cost z + (zs.map cost).sum := by rfl
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [partitions, ite_eq_right (by omega), ite_eq_right (by omega)]
      apply List.mem_flatMap.mpr
      refine ⟨z - 1, List.mem_range.mpr (by omega), ?_⟩
      dsimp only
      rw [show z - 1 + 1 = z by omega, show (z :: zs).sum - z = zs.sum by omega]
      rw [ite_eq_left (by omega)]
      apply List.mem_map.mpr
      exact ⟨zs, ih hcost_tail
        (fun w hw => ⟨(hx w (by simp [hw])).1, (List.pairwise_cons.mp hs).1 w hw⟩)
        (List.pairwise_cons.mp hs).2 (by omega) (by omega), rfl⟩

/-- Generated partitions satisfy the part bound, ordering, mass and budget. -/
theorem partitions_sound {cost : ℕ → ℕ} {fuel mass budget top : ℕ} {xs : List ℕ}
    (h : xs ∈ partitions cost fuel mass budget top) :
    (∀ z ∈ xs, 0 < z ∧ z ≤ top) ∧ xs.Pairwise (fun a b => b ≤ a) ∧
      xs.sum = mass ∧ (xs.map cost).sum ≤ budget := by
  induction fuel generalizing mass budget top xs with
  | zero =>
    by_cases hm : mass = 0
    · simp only [partitions, ite_eq_left hm, List.mem_singleton] at h
      subst xs
      simp [hm]
    · simp [partitions, hm] at h
  | succ fuel ih =>
    by_cases hm : mass = 0
    · simp only [partitions, ite_eq_left hm, List.mem_singleton] at h
      subst xs
      simp [hm]
    by_cases hb : mass > budget
    · simp [partitions, hm, hb] at h
    simp only [partitions, ite_eq_right hm, ite_eq_right hb, List.mem_flatMap] at h
    obtain ⟨k, hk, h⟩ := h
    have hk' := List.mem_range.mp hk
    let z := k + 1
    change xs ∈ (if cost z + (mass - z) ≤ budget then
      (partitions cost fuel (mass - z) (budget - cost z) z).map (z :: ·) else []) at h
    by_cases hcost : cost z + (mass - z) ≤ budget
    · rw [ite_eq_left hcost] at h
      obtain ⟨zs, hzs, rfl⟩ := List.mem_map.mp h
      obtain ⟨hpos, hsorted, hmass, hbudget⟩ := ih hzs
      have htop : z ≤ top := by dsimp [z]; omega
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun w hw => (hpos w hw).2, hsorted⟩, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨Nat.succ_pos _, htop⟩
        · exact ⟨(hpos w hw).1, (hpos w hw).2.trans htop⟩
      · rw [List.sum_cons, hmass]
        dsimp [z]
        omega
      · change cost z + (zs.map cost).sum ≤ budget
        omega
    · simp [hcost] at h

/-- Below saturation the excess over the right side increases with k, and
above saturation it decreases. Clip both adjacent integers to the domain. -/
theorem le_of_breakpoints {base d h u q low k offset : ℕ}
    (hu : 0 < u) (hdu : d ≤ u) (hk : low ≤ k)
    (left : base + min (max low (q / u) * u) q ≤ d * (h + max low (q / u)) + offset)
    (right : base + min (max low (q / u + 1) * u) q ≤
      d * (h + max low (q / u + 1)) + offset) :
    base + min (k * u) q ≤ d * (h + k) + offset := by
  by_cases hq : k ≤ q / u
  · have hlow : low ≤ q / u := hk.trans hq
    rw [max_eq_right hlow, min_eq_left ((Nat.le_div_iff_mul_le hu).mp le_rfl)] at left
    rw [min_eq_left ((Nat.le_div_iff_mul_le hu).mp hq)]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hq
    simp only [ht, Nat.add_mul, Nat.mul_add] at left ⊢
    have hmul : d * t ≤ t * u := by
      rw [Nat.mul_comm d t]
      exact Nat.mul_le_mul_left t hdu
    omega
  · let r := max low (q / u + 1)
    have hr : r ≤ k := max_le hk (by omega)
    have hsat : q ≤ r * u :=
      ((Nat.div_lt_iff_lt_mul hu).mp (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))).le
    have hmono := Nat.mul_le_mul_left d (Nat.add_le_add_left hr h)
    change base + min (r * u) q ≤ d * (h + r) + offset at right
    rw [min_eq_right hsat] at right
    exact (Nat.add_le_add_left (min_le_right (k * u) q) base).trans
      (right.trans (Nat.add_le_add_right hmono _))

end WrappedPartitions

/-- Candidate pairs at a fixed cap. The outside shift forces the sum of the
two largest-minus-third-largest spreads to be at most 23. -/
private def wrappedCases (c : ℕ) : List (List ℕ × List ℕ) :=
  (List.range ((4*c - 57)/2 + 1)).flatMap fun y =>
    (WrappedPartitions.partitions (capCost c) y y (4*c-57-y) 40).flatMap fun b =>
      if topSpread b ≤ 23 then
        ((WrappedPartitions.partitions (capCost c) (57+y) (57+y) (4*c-partitionCost c b) 40).filter
          (fun a => decide (topSpread a + topSpread b ≤ 23))).map (fun a => (a,b))
      else []

/-- On the checked cap range, the generator enumerates exactly the eligible pairs. -/
theorem wrappedCases_complete {c : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 23) (a b : List ℕ) :
    (a, b) ∈ wrappedCases c ↔
      (∀ z ∈ a, 0 < z ∧ z ≤ 40) ∧ (∀ z ∈ b, 0 < z ∧ z ≤ 40) ∧
      a.Pairwise (fun x y => y ≤ x) ∧ b.Pairwise (fun x y => y ≤ x) ∧
      a.sum = 57 + b.sum ∧ partitionCost c a + partitionCost c b ≤ 4*c ∧
      topSpread a + topSpread b ≤ 23 := by
  constructor
  · intro h
    obtain ⟨y, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨bs, hbs, h⟩ := List.mem_flatMap.mp h
    split at h
    next =>
      obtain ⟨as, has, heq⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨has, hspread⟩ := List.mem_filter.mp has
      obtain ⟨ha, hsa, hma, hca⟩ := WrappedPartitions.partitions_sound has
      obtain ⟨hb, hsb, hmb, hcb⟩ := WrappedPartitions.partitions_sound hbs
      change partitionCost c as ≤ _ at hca
      change partitionCost c bs ≤ _ at hcb
      refine ⟨ha, hb, hsa, hsb, hmb ▸ hma, ?_, of_decide_eq_true hspread⟩
      omega
    next => simp at h
  · rintro ⟨ha, hb, hsa, hsb, hm, hc, hspread⟩
    have hma := partition_mass_le_cost hlo hhi a (fun z hz => (ha z hz).2)
    have hmb := partition_mass_le_cost hlo hhi b (fun z hz => (hb z hz).2)
    apply List.mem_flatMap.mpr
    refine ⟨b.sum, List.mem_range.mpr (by omega), ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨b, WrappedPartitions.partitions_complete b
      (fun z hz => occupancy_le_cost hlo hhi (hb z hz).2) hb hsb (by omega) (by change partitionCost c b ≤ _; omega), ?_⟩
    rw [ite_eq_left (by omega)]
    apply List.mem_map.mpr
    refine ⟨a, List.mem_filter.mpr ⟨?_, by simpa only [decide_eq_true_eq] using hspread⟩, rfl⟩
    rw [← hm]
    exact WrappedPartitions.partitions_complete a
      (fun z hz => occupancy_le_cost hlo hhi (ha z hz).2) ha hsa (by omega) (by change partitionCost c a ≤ _; omega)

private def occupancySquares (xs : List ℕ) : ℕ :=
  (xs.map (fun z => z ^ 2)).sum

private def totalPairs (a b : List ℕ) : ℕ :=
  a.sum ^ 2 + b.sum ^ 2

private def crossPairs (a b : List ℕ) : ℕ :=
  totalPairs a b - occupancySquares (a ++ b)

private def outsidePerShift (c : ℕ) (a b : List ℕ) : ℕ :=
  a.sum + b.sum - max c (topSpread a + topSpread b)

private def horizontalBaseline (h : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map (baselineBound h)).sum

private def prefixRankBound (h c : ℕ) (a b : List ℕ) (i j : ℕ) : ℕ :=
  let selected := a.take i ++ b.take j
  let rest := a.drop i ++ b.drop j
  rankGroupedBound h c (partitionCost c a + partitionCost c b)
    selected.sum (selected.filter (fun z => z % 3 != 0)).length rest.sum
    (occupancySquares rest)

/-- Minimum over the per-fiber baseline and every pair of prefix lengths. -/
private def horizontalCap (h c : ℕ) (a b : List ℕ) : ℕ :=
  let bounds := (List.range (a.length + 1)).flatMap fun i =>
    (List.range (b.length + 1)).map fun j => prefixRankBound h c a b i j
  bounds.foldl min (horizontalBaseline h (a ++ b))

private theorem foldl_min_le (bounds : List ℕ) (start : ℕ) :
    bounds.foldl min start ≤ start := by
  induction bounds generalizing start with
  | nil => rfl
  | cons x xs ih => exact (ih (min start x)).trans (min_le_left _ _)

private theorem horizontalCap_le_baseline (h c : ℕ) (a b : List ℕ) :
    horizontalCap h c a b ≤ horizontalBaseline h (a ++ b) :=
  foldl_min_le _ _

private theorem horizontalBaseline_le_squares (h : ℕ) (xs : List ℕ) :
    horizontalBaseline h xs ≤ occupancySquares xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons z zs ih =>
    exact Nat.add_le_add (min_le_left _ _) ih

private theorem occupancySquares_le_sum_sq (xs : List ℕ) :
    occupancySquares xs ≤ xs.sum ^ 2 := by
  induction xs with
  | nil => decide
  | cons z zs ih =>
    change z ^ 2 + occupancySquares zs ≤ (z + zs.sum) ^ 2
    exact (Nat.add_le_add_left ih _).trans (by nlinarith only [Nat.zero_le (z * zs.sum)])

private theorem horizontalCap_add_crossPairs_le_totalPairs (h c : ℕ) (a b : List ℕ) :
    horizontalCap h c a b + crossPairs a b ≤ totalPairs a b := by
  have hs : occupancySquares (a ++ b) ≤ totalPairs a b := by
    simpa only [occupancySquares, totalPairs, List.map_append, List.sum_append]
      using Nat.add_le_add (occupancySquares_le_sum_sq a) (occupancySquares_le_sum_sq b)
  have hh := (horizontalCap_le_baseline h c a b).trans
    (horizontalBaseline_le_squares h (a ++ b))
  unfold crossPairs
  omega

private def scoreTarget (a b : List ℕ) (h k : ℕ) : ℕ :=
  (a.sum + b.sum - 24) * (h + k) + 576

private def breakpointCheck (c : ℕ) (a b : List ℕ) (h k : ℕ) : Bool :=
  let target := scoreTarget a b h k
  let outside := min (k * outsidePerShift c a b) (crossPairs a b)
  decide (totalPairs a b ≤ target) ||
    decide (horizontalBaseline h (a ++ b) + outside ≤ target) ||
    decide (horizontalCap h c a b + outside ≤ target)

private theorem breakpointCheck_sound {c h k : ℕ} {a b : List ℕ}
    (hx : breakpointCheck c a b h k = true) :
    horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      scoreTarget a b h k := by
  simp only [breakpointCheck, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with (ht | hb) | hc
  · exact ((Nat.add_le_add_left (min_le_right _ _) _).trans
      (horizontalCap_add_crossPairs_le_totalPairs h c a b)).trans ht
  · exact (Nat.add_le_add_right (horizontalCap_le_baseline h c a b) _).trans hb
  · exact hc

private def wrappedRow (c : ℕ) (ab : List ℕ × List ℕ) : Bool :=
  let (a, b) := ab
  let u := outsidePerShift c a b
  let q := crossPairs a b
  decide (0 < u) && decide (a.sum + b.sum - 24 ≤ u) &&
    decide (totalPairs a b ≤ (a.sum + b.sum - 24) * 81 + 576) &&
    (List.range' 4 76).all (fun h =>
      let low := max 1 (28 - h)
      breakpointCheck c a b h (max low (q / u)) &&
        breakpointCheck c a b h (max low (q / u + 1)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem wrappedRows_checked (c : Fin 10) :
    (wrappedCases (14 + c.val)).all (wrappedRow (14 + c.val)) = true := by
  fin_cases c <;> decide +kernel

/-- Numerical bound for every wrapped transverse case. -/
private theorem wrapped_numeric_bound {c h k : ℕ} {a b : List ℕ}
    (hc₁ : 14 ≤ c) (hc₂ : c ≤ 23) (hab : (a, b) ∈ wrappedCases c)
    (hh : 4 ≤ h) (hk : 1 ≤ k) (hhk : 28 ≤ h + k) :
    horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      (a.sum + b.sum - 24) * (h + k) + 576 := by
  have rows := wrappedRows_checked ⟨c - 14, by omega⟩
  dsimp only at rows
  rw [show 14 + (c - 14) = c by omega] at rows
  have row := List.all_eq_true.mp rows (a, b) hab
  simp only [wrappedRow, Bool.and_eq_true, decide_eq_true_eq] at row
  obtain ⟨⟨⟨hu, hdu⟩, htotal⟩, hchecks⟩ := row
  by_cases hlarge : 81 ≤ h + k
  · exact ((Nat.add_le_add_left (min_le_right _ _) _).trans
      (horizontalCap_add_crossPairs_le_totalPairs h c a b)).trans
      (htotal.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlarge) _))
  · have hhmem : h ∈ List.range' 4 76 := List.mem_range'.mpr
      ⟨h - 4, by omega, by omega⟩
    have hx := List.all_eq_true.mp hchecks h hhmem
    rw [Bool.and_eq_true] at hx
    have hlow : max 1 (28 - h) ≤ k := max_le hk (by omega)
    exact WrappedPartitions.le_of_breakpoints hu hdu hlow (breakpointCheck_sound hx.1) (breakpointCheck_sound hx.2)

def wrappedPartitionSquares (xs : List ℕ) : ℕ := (xs.map (fun z => z ^ 2)).sum

def wrappedPartitionRankBound (c h : ℕ) (a b : List ℕ) (i j : ℕ) : ℕ :=
  let p := partitionCost c a + partitionCost c b
  let selected := a.take i ++ b.take j
  let rest := a.drop i ++ b.drop j
  rankGroupedBound h c p selected.sum (selected.countP (fun z => decide (z % 3 ≠ 0)))
    rest.sum (wrappedPartitionSquares rest)

def wrappedPartitionHorizontalCap (c h : ℕ) (a b : List ℕ) : ℕ :=
  let baseline := ((a ++ b).map (baselineBound h)).sum
  let choices := (List.range (a.length + 1)).flatMap fun i =>
    (List.range (b.length + 1)).map fun j => wrappedPartitionRankBound c h a b i j
  choices.foldl min baseline

/-- Numerical implication needed for the live transverse branch. The outer minimum
allows the independent total-pair bound, including for large shift counts. -/
def WrappedPartitionImplication24 : Prop :=
  ∀ (c : ℕ) (a b : List ℕ) (h k : ℕ),
    14 ≤ c → c ≤ 23 → (a, b) ∈ wrappedCases c → 4 ≤ h → 1 ≤ k → 28 ≤ h + k →
    let M := a.sum + b.sum
    let totalPairs := a.sum ^ 2 + b.sum ^ 2
    let crossPairs := totalPairs - wrappedPartitionSquares (a ++ b)
    let outsidePerShift := M - max c (topSpread a + topSpread b)
    min (wrappedPartitionHorizontalCap c h a b + min (k * outsidePerShift) crossPairs)
      totalPairs ≤ (M - 24) * (h + k) + 576

private theorem wrappedPartitionHorizontalCap_eq_horizontalCap (c h : ℕ) (a b : List ℕ) :
    wrappedPartitionHorizontalCap c h a b = horizontalCap h c a b := by
  have predicate_eq : (fun z : ℕ => decide (z % 3 ≠ 0)) = (fun z : ℕ => z % 3 != 0) := by
    funext z
    by_cases hz : z % 3 = 0 <;> simp [hz]
  simp only [wrappedPartitionHorizontalCap, horizontalCap, horizontalBaseline,
    wrappedPartitionRankBound, prefixRankBound, wrappedPartitionSquares, occupancySquares,
    List.countP_eq_length_filter, predicate_eq]

theorem wrapped_partition_implication24 : WrappedPartitionImplication24 := by
  intro c a b h k hc₁ hc₂ hab hh hk hhk
  change min (wrappedPartitionHorizontalCap c h a b +
      min (k * outsidePerShift c a b) (crossPairs a b)) (totalPairs a b) ≤
    (a.sum + b.sum - 24) * (h + k) + 576
  rw [wrappedPartitionHorizontalCap_eq_horizontalCap]
  exact (min_le_left _ _).trans (wrapped_numeric_bound hc₁ hc₂ hab hh hk hhk)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
