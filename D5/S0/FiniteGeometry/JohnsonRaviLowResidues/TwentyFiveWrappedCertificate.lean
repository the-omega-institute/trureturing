/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrapped.wrapped_transverse25; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate.wrappedCases
   digest: Partition charges and overlap bounds for the distance twenty-five wrapped transverse branch. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open CappedAxes WrappedFibers
open scoped BigOperators Classical

private def cap24Costs : Array ℕ :=
  #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40]

/-- The only new row is for cap 24. Below cap 24 use the pinned table directly. -/
def capCost25 (c z : ℕ) : ℕ :=
  if c = 24 then cap24Costs.getD z 0 else capCost c z

private def sliceCosts (mass : ℕ) : List ℕ :=
  (List.range 28).flatMap fun a =>
    (List.range (28 - a)).filterMap fun i =>
      let b := a + i
      let d := mass - (a + b)
      if b ≤ d ∧ d ≤ 27 ∧ d - a ≤ 24 ∧ a + b + d = mass then
        some (d - a + profileThree a + profileThree b + profileThree d)
      else none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cap24_exact_min (z : Fin 41) :
    (sliceCosts z.val).min? = some (capCost25 24 z.val) := by
  revert z
  decide +kernel

private theorem cap24_le_slice_ordered {a b d : ℕ}
    (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ 27)
    (hsize : a + b + d ≤ 40) (hspread : d - a ≤ 24) :
    capCost25 24 (a + b + d) ≤ d - a + profileThree a + profileThree b + profileThree d := by
  have h := cap24_exact_min ⟨a + b + d, by omega⟩
  apply (List.min?_eq_some_iff.mp h).2
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
  refine ⟨b - a, List.mem_range.mpr (by omega), ?_⟩
  dsimp only
  rw [show a + (b - a) = b by omega, show a + b + d - (a + b) = d by omega]
  simp [hbd, hd, hspread]

private theorem cap24_le_slice {a b d : ℕ}
    (ha : a ≤ 27) (hb : b ≤ 27) (hd : d ≤ 27)
    (hsize : a + b + d ≤ 40) (hspread : spread a b d ≤ 24) :
    capCost25 24 (a + b + d) ≤
      spread a b d + (profileThree a + profileThree b + profileThree d) := by
  have permute (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 27)
      (ht : x + y + z = a + b + d) (hs : spread x y z = spread a b d)
      (hp : profileThree x + profileThree y + profileThree z =
        profileThree a + profileThree b + profileThree d) :
      capCost25 24 (a + b + d) ≤
        spread a b d + (profileThree a + profileThree b + profileThree d) := by
    have hs' : spread x y z = z - x := by
      unfold spread
      rw [max_eq_right hyz, max_eq_right (hxy.trans hyz), min_eq_left hyz, min_eq_left hxy]
    have h := cap24_le_slice_ordered hxy hyz hz (ht ▸ hsize) (by omega)
    rw [ht] at h
    omega
  rcases (show (a ≤ b ∧ b ≤ d) ∨ (a ≤ d ∧ d ≤ b) ∨ (b ≤ a ∧ a ≤ d) ∨
    (b ≤ d ∧ d ≤ a) ∨ (d ≤ a ∧ a ≤ b) ∨ (d ≤ b ∧ b ≤ a) by omega) with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact permute a b d h₁ h₂ hd rfl rfl rfl
  · apply permute a d b h₁ h₂ hb <;> (try unfold spread) <;> ac_rfl
  · apply permute b a d h₁ h₂ hd <;> (try unfold spread) <;> ac_rfl
  · apply permute b d a h₁ h₂ ha <;> (try unfold spread) <;> ac_rfl
  · apply permute d a b h₁ h₂ hb <;> (try unfold spread) <;> ac_rfl
  · apply permute d b a h₁ h₂ ha <;> (try unfold spread) <;> ac_rfl

private theorem cap24_le_basisLoss (B : Finset (Ambient 4)) (hsize : B.card ≤ 40)
    (hcap : ∀ i, axisLoss B i ≤ 24) : capCost25 24 B.card ≤ basisLoss B coordinateAxis := by
  let S := coordinateSlice B
  have hcard : B.card = (S 0).card + (S 1).card + (S 2).card := by
    rw [card_eq_sum_productFibers (splitLast 3), ternary_sum]
  have hspread := lastAxis_loss_ge_spread B
  change spread (S 0).card (S 1).card (S 2).card ≤
    B.card - shiftCount B (coordinateAxis (Fin.last 3)) at hspread
  have hcap' : B.card - shiftCount B (coordinateAxis (Fin.last 3)) ≤ 24 :=
    hcap (Fin.last 3)
  have hpieces :
      basisLoss B (fun i : Fin 3 => coordinateAxis i.castSucc) =
        basisLoss (S 0) coordinateAxis + basisLoss (S 1) coordinateAxis +
          basisLoss (S 2) coordinateAxis := by
    rw [basisLoss_eq_sum_fibers (splitLast 3) B _ coordinateAxis splitLast_castSucc, ternary_sum]
  have hsplit : basisLoss B coordinateAxis =
      basisLoss B (fun i : Fin 3 => coordinateAxis i.castSucc) +
        (B.card - shiftCount B (coordinateAxis (Fin.last 3))) := Fin.sum_univ_castSucc _
  have h₀ := coordinateBasisLoss_three (S 0)
  have h₁ := coordinateBasisLoss_three (S 1)
  have h₂ := coordinateBasisLoss_three (S 2)
  rw [hcard, hsplit, hpieces]
  refine (cap24_le_slice (slice_card_bound B 0) (slice_card_bound B 1)
    (slice_card_bound B 2) (hcard ▸ hsize) (hspread.trans hcap')).trans ?_
  change spread (S 0).card (S 1).card (S 2).card +
    (profileThree (S 0).card + profileThree (S 1).card + profileThree (S 2).card) ≤ _
  change profileThree (S 0).card ≤ basisLoss (S 0) coordinateAxis at h₀
  change profileThree (S 1).card ≤ basisLoss (S 1) coordinateAxis at h₁
  change profileThree (S 2).card ≤ basisLoss (S 2) coordinateAxis at h₂
  omega

attribute [local instance] submoduleFintype

/-- The cap-specific charges for the two majority edits add within the original
basis loss, using the predecessor's directional decomposition. -/
private theorem cap24_edit_budget {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ 24) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∑ w, capCost25 24 (productFiber e (B \ C) w).card) +
      (∑ w, capCost25 24 (productFiber e (C \ B) w).card) ≤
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
      (hcap : ∀ i, loss (productFiber e E w) i ≤ 24) :
      capCost25 24 (productFiber e E w).card ≤ ∑ i, loss (productFiber e E w) i := by
    let T := (productFiber e E w).map (Module.Basis.span hf).equivFun.toEquiv.toEmbedding
    have hcard : T.card = (productFiber e E w).card := card_map _
    have haxis := (spanFiber_transport_axis E f hf w).2.2
    have h := cap24_le_basisLoss T (hcard ▸ hsize)
      (fun i => (haxis i).trans_le (hcap i))
    rw [hcard] at h
    exact h.trans_eq (sum_congr rfl fun i _ => haxis i)
  have hsize (w) : (X w).card + (Y w).card ≤ 40 := (hprev.2.1 w).2.1
  change (∑ w, capCost25 24 (X w).card) + (∑ w, capCost25 24 (Y w).card) ≤ _
  have hsum := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun i _ => hsplit i)
  rw [← sum_add_distrib, hsum, sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add
    (charge (B \ C) w (by have := hsize w; change (X w).card ≤ 40; omega)
      (fun i => (Nat.le_add_right _ _).trans ((hpart w i).trans (hbasis i))))
    (charge (C \ B) w (by have := hsize w; change (Y w).card ≤ 40; omega)
      (fun i => (Nat.le_add_left _ _).trans ((hpart w i).trans (hbasis i))))

theorem cap_edit_budget25 {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f)
    (cap : ℕ)
    (hbasis : ∀ i, B.card - shiftCount B (f i) ≤ cap) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∑ w, capCost25 cap (productFiber e (B \ C) w).card) +
      (∑ w, capCost25 cap (productFiber e (C \ B) w).card) ≤
      ∑ i, (B.card - shiftCount B (f i)) := by
  by_cases hc : cap = 24
  · subst cap
    exact cap24_edit_budget B f hf hbasis
  · simpa only [capCost25, ite_eq_right hc] using cap_edit_budget B f hf cap hbasis

def partitionCost (c : ℕ) (xs : List ℕ) : ℕ := (xs.map (capCost25 c)).sum

private theorem occupancy_le_cost_check (c : Fin 11) (z : Fin 41) :
    z.val ≤ capCost25 (14 + c.val) z.val := by
  revert c z
  decide +kernel

private theorem occupancy_le_cost {c z : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 24) (hz : z ≤ 40) :
    z ≤ capCost25 c z := by
  have h := occupancy_le_cost_check ⟨c - 14, by omega⟩ ⟨z, by omega⟩
  dsimp only at h
  rwa [show 14 + (c - 14) = c by omega] at h

private theorem partition_mass_le_cost {c : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 24) (xs : List ℕ)
    (hx : ∀ z ∈ xs, z ≤ 40) : xs.sum ≤ partitionCost c xs := by
  induction xs with
  | nil => simp [partitionCost]
  | cons z zs ih =>
    exact Nat.add_le_add (occupancy_le_cost hlo hhi (hx z (by simp)))
      (ih fun w hw => hx w (by simp [hw]))

/-- Enumerate sorted positive partitions by a decreasing occupancy cap.
The mass cost test prunes every branch that exceeds the remaining budget. -/
private def partitions (c : ℕ) : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, mass, _, _ => if mass = 0 then [[]] else []
  | fuel + 1, mass, budget, top =>
    if mass = 0 then [[]]
    else if mass > budget then []
    else (List.range (min top mass)).flatMap fun k =>
      let z := k + 1
      if capCost25 c z + (mass - z) ≤ budget then
        (partitions c fuel (mass - z) (budget - capCost25 c z) z).map (z :: ·)
      else []

private theorem partitions_complete {c fuel budget top : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 24)
    (xs : List ℕ) (ht : top ≤ 40)
    (hx : ∀ z ∈ xs, 0 < z ∧ z ≤ top)
    (hs : xs.Pairwise (fun a b => b ≤ a))
    (hf : xs.sum ≤ fuel) (hb : partitionCost c xs ≤ budget) :
    xs ∈ partitions c fuel xs.sum budget top := by
  induction xs generalizing fuel budget top with
  | nil =>
    cases fuel <;> simp [partitions]
  | cons z zs ih =>
    have hz := hx z (by simp)
    have hmass := partition_mass_le_cost hlo hhi (z :: zs) (fun w hw => (hx w hw).2.trans ht)
    have htail := partition_mass_le_cost hlo hhi zs (fun w hw => (hx w (by simp [hw])).2.trans ht)
    have hsum : (z :: zs).sum = z + zs.sum := by simp
    have hcost : partitionCost c (z :: zs) = capCost25 c z + partitionCost c zs := by rfl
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
      exact ⟨zs, ih (hz.2.trans ht)
        (fun w hw => ⟨(hx w (by simp [hw])).1, (List.pairwise_cons.mp hs).1 w hw⟩)
        (List.pairwise_cons.mp hs).2 (by omega) (by omega), rfl⟩

private theorem partitions_sound {c fuel mass budget top : ℕ} {xs : List ℕ}
    (h : xs ∈ partitions c fuel mass budget top) :
    (∀ z ∈ xs, 0 < z ∧ z ≤ top) ∧ xs.Pairwise (fun a b => b ≤ a) ∧
      xs.sum = mass ∧ partitionCost c xs ≤ budget := by
  induction fuel generalizing mass budget top xs with
  | zero =>
    by_cases hm : mass = 0
    · simp only [partitions, ite_eq_left hm, List.mem_singleton] at h
      subst xs
      simp [hm, partitionCost]
    · simp [partitions, hm] at h
  | succ fuel ih =>
    by_cases hm : mass = 0
    · simp only [partitions, ite_eq_left hm, List.mem_singleton] at h
      subst xs
      simp [hm, partitionCost]
    by_cases hb : mass > budget
    · simp [partitions, hm, hb] at h
    simp only [partitions, ite_eq_right hm, ite_eq_right hb, List.mem_flatMap] at h
    obtain ⟨k, hk, h⟩ := h
    have hk' := List.mem_range.mp hk
    let z := k + 1
    change xs ∈ (if capCost25 c z + (mass - z) ≤ budget then
      (partitions c fuel (mass - z) (budget - capCost25 c z) z).map (z :: ·) else []) at h
    by_cases hcost : capCost25 c z + (mass - z) ≤ budget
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
      · change capCost25 c z + partitionCost c zs ≤ budget
        omega
    · simp [hcost] at h

private def wrappedCasesAtMass (c y : ℕ) : List (List ℕ × List ℕ) :=
    (partitions c y y (4*c-56-y) 40).flatMap fun b =>
      if topSpread b ≤ 24 then
        ((partitions c (56+y) (56+y) (4*c-partitionCost c b) 40).filter
          (fun a => decide (topSpread a + topSpread b ≤ 24))).map (fun a => (a,b))
      else []

/-- Candidate pairs at a fixed cap. The outside shift forces the sum of the
two largest-minus-third-largest spreads to be at most 24. -/
private def wrappedCases (c : ℕ) : List (List ℕ × List ℕ) :=
  (List.range ((4*c - 56)/2 + 1)).flatMap (wrappedCasesAtMass c)

/-- On the checked cap range, the generator covers every eligible pair. -/
private theorem wrappedCases_complete {c : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 24) (a b : List ℕ) :
    (a, b) ∈ wrappedCases c ↔
      (∀ z ∈ a, 0 < z ∧ z ≤ 40) ∧ (∀ z ∈ b, 0 < z ∧ z ≤ 40) ∧
      a.Pairwise (fun x y => y ≤ x) ∧ b.Pairwise (fun x y => y ≤ x) ∧
      a.sum = 56 + b.sum ∧ partitionCost c a + partitionCost c b ≤ 4*c ∧
      topSpread a + topSpread b ≤ 24 := by
  constructor
  · intro h
    obtain ⟨y, _, h⟩ := List.mem_flatMap.mp h
    unfold wrappedCasesAtMass at h
    obtain ⟨bs, hbs, h⟩ := List.mem_flatMap.mp h
    split at h
    next =>
      obtain ⟨as, has, heq⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨has, hspread⟩ := List.mem_filter.mp has
      obtain ⟨ha, hsa, hma, hca⟩ := partitions_sound has
      obtain ⟨hb, hsb, hmb, hcb⟩ := partitions_sound hbs
      refine ⟨ha, hb, hsa, hsb, hmb ▸ hma, ?_, of_decide_eq_true hspread⟩
      omega
    next => simp at h
  · rintro ⟨ha, hb, hsa, hsb, hm, hc, hspread⟩
    have hma := partition_mass_le_cost hlo hhi a (fun z hz => (ha z hz).2)
    have hmb := partition_mass_le_cost hlo hhi b (fun z hz => (hb z hz).2)
    apply List.mem_flatMap.mpr
    refine ⟨b.sum, List.mem_range.mpr (by omega), ?_⟩
    unfold wrappedCasesAtMass
    apply List.mem_flatMap.mpr
    refine ⟨b, partitions_complete hlo hhi b (by decide) hb hsb (by omega) (by omega), ?_⟩
    rw [ite_eq_left (by omega)]
    apply List.mem_map.mpr
    refine ⟨a, List.mem_filter.mpr ⟨?_, by simpa only [decide_eq_true_eq] using hspread⟩, rfl⟩
    rw [← hm]
    exact partitions_complete hlo hhi a (by decide) ha hsa (by omega) (by omega)

private def occupancySquares (xs : List ℕ) : ℕ :=
  (xs.map (fun z => z ^ 2)).sum

def totalPairs (a b : List ℕ) : ℕ :=
  a.sum ^ 2 + b.sum ^ 2

def crossPairs (a b : List ℕ) : ℕ :=
  totalPairs a b - occupancySquares (a ++ b)

def outsidePerShift (c : ℕ) (a b : List ℕ) : ℕ :=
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
def horizontalCap (h c : ℕ) (a b : List ℕ) : ℕ :=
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
  (a.sum + b.sum - 25) * (h + k) + 625

/-- Below saturation the excess over the right side increases with k, and
above saturation it decreases. Clip both adjacent integers to the domain. -/
private theorem le_of_breakpoints {base d h u q low k : ℕ}
    (hu : 0 < u) (hdu : d ≤ u) (hk : low ≤ k)
    (left : base + min (max low (q / u) * u) q ≤ d * (h + max low (q / u)) + 625)
    (right : base + min (max low (q / u + 1) * u) q ≤
      d * (h + max low (q / u + 1)) + 625) :
    base + min (k * u) q ≤ d * (h + k) + 625 := by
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
    change base + min (r * u) q ≤ d * (h + r) + 625 at right
    rw [min_eq_right hsat] at right
    exact (Nat.add_le_add_left (min_le_right (k * u) q) base).trans
      (right.trans (Nat.add_le_add_right hmono _))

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

/-- Upper affine support to the predecessor's baseline, choosing the saturated
formula for fibers whose saturation threshold is at most t. -/
private def fiberSlope (t z : ℕ) : ℕ :=
  if z + modThreeDefect z ≤ t then 0 else z - modThreeDefect z

private def fiberOffset (t z : ℕ) : ℕ :=
  if z + modThreeDefect z ≤ t then z^2 else modThreeDefect z

private def lineSlope (xs : List ℕ) (t : ℕ) : ℕ := (xs.map (fiberSlope t)).sum
private def lineOffset (xs : List ℕ) (t : ℕ) : ℕ := (xs.map (fiberOffset t)).sum

private theorem baseline_le_line (xs : List ℕ) (h t : ℕ) (hh : 1 ≤ h) :
    horizontalBaseline h xs ≤ h * lineSlope xs t + lineOffset xs t := by
  induction xs with
  | nil => simp [horizontalBaseline, lineSlope, lineOffset]
  | cons z xs ih =>
    have bound : baselineBound h z ≤ h * fiberSlope t z + fiberOffset t z := by
      unfold fiberSlope fiberOffset baselineBound
      split
      next => simp
      next =>
        apply (min_le_right _ _).trans
        have hz : modThreeDefect z ≤ z := by
          by_cases he : z = 0
          · subst z; decide
          · unfold modThreeDefect; split <;> omega
        have hmul₁ := Nat.mul_le_mul_left h hz
        have hmul₂ := Nat.mul_le_mul_right (modThreeDefect z) (show h-1 ≤ h by omega)
        rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
        simp only [Nat.one_mul]
        omega
    change baselineBound h z + horizontalBaseline h xs ≤
      h * (fiberSlope t z + lineSlope xs t) + (fiberOffset t z + lineOffset xs t)
    rw [Nat.mul_add]
    omega

private theorem transpose_outside {d u q k : ℕ} (hdu : d ≤ u) :
    u * min (k*u) q ≤ u * (d*k) + (u-d)*q := by
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hdu
  rw [Nat.add_sub_cancel_left]
  by_cases hq : k * (d+δ) ≤ q
  · rw [min_eq_left hq]
    calc
      _ = (d+δ)*(d*k) + δ*(k*(d+δ)) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left δ hq) _
  · have hq' : q ≤ k*(d+δ) := by omega
    rw [min_eq_right hq']
    calc
      _ = d*q + δ*q := Nat.add_mul _ _ _
      _ ≤ d*(k*(d+δ)) + δ*q := Nat.add_le_add_right (Nat.mul_le_mul_left d hq') _
      _ = _ := by ring

private def affineCheck (c : ℕ) (a b : List ℕ) : Bool :=
  let xs := a ++ b
  let d := a.sum + b.sum - 25
  let u := outsidePerShift c a b
  let q := crossPairs a b
  xs.any fun z =>
    let t := z + modThreeDefect z
    let l := lineSlope xs (t-1)
    let r := lineSlope xs t
    decide (d ≤ l) && decide (r ≤ d) &&
      decide (u*(t*l + lineOffset xs (t-1)) + (u-d)*q ≤ u*(d*t+625)) &&
      decide (u*(t*r + lineOffset xs t) + (u-d)*q ≤ u*(d*t+625))

private theorem affineCheck_sound {c h k : ℕ} {a b : List ℕ}
    (hu : 0 < outsidePerShift c a b)
    (hdu : a.sum+b.sum-25 ≤ outsidePerShift c a b) (hh : 1 ≤ h)
    (hcheck : affineCheck c a b = true) :
    horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      scoreTarget a b h k := by
  let xs := a ++ b
  let d := a.sum+b.sum-25
  let u := outsidePerShift c a b
  let q := crossPairs a b
  have hO : u * min (k*u) q ≤ u*(d*k) + (u-d)*q := transpose_outside hdu
  have hB : horizontalCap h c a b ≤ horizontalBaseline h xs := horizontalCap_le_baseline h c a b
  obtain ⟨z, _, hz⟩ := List.any_eq_true.mp hcheck
  let t := z + modThreeDefect z
  let l := lineSlope xs (t-1)
  let r := lineSlope xs t
  change (decide (d ≤ l) && decide (r ≤ d) &&
    decide (u*(t*l + lineOffset xs (t-1)) + (u-d)*q ≤ u*(d*t+625)) &&
    decide (u*(t*r + lineOffset xs t) + (u-d)*q ≤ u*(d*t+625))) = true at hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨hl, hr⟩, hleft⟩, hright⟩ := hz
  have hline (s o : ℕ) (hm : d*t + h*s ≤ d*h + t*s)
      (hval : u*(t*s+o) + (u-d)*q ≤ u*(d*t+625))
      (hb : horizontalBaseline h xs ≤ h*s+o) :
      horizontalCap h c a b + min (k*u) q ≤ d*(h+k)+625 := by
    have hmul := Nat.mul_le_mul_left u hm
    have hbase := Nat.mul_le_mul_left u (hB.trans hb)
    apply Nat.le_of_mul_le_mul_left _ hu
    change u*(horizontalCap h c a b + min (k*u) q) ≤ u*(d*(h+k)+625)
    simp only [Nat.mul_add] at hmul hbase hval ⊢
    omega

  change horizontalCap h c a b + min (k*u) q ≤ d*(h+k)+625
  by_cases ht : h ≤ t
  · apply hline l (lineOffset xs (t-1)) _ hleft (baseline_le_line xs h (t-1) hh)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ht
    rw [hj]
    simp only [Nat.mul_add, Nat.add_mul]
    have hj' := Nat.mul_le_mul_right j hl
    rw [Nat.mul_comm l j] at hj'
    omega
  · apply hline r (lineOffset xs t) _ hright (baseline_le_line xs h t hh)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show t ≤ h by omega)
    rw [hj]
    simp only [Nat.mul_add, Nat.add_mul]
    have hj' := Nat.mul_le_mul_right j hr
    rw [Nat.mul_comm r j] at hj'
    omega

private def wrappedRow (c : ℕ) (ab : List ℕ × List ℕ) : Bool :=
  let (a, b) := ab
  let u := outsidePerShift c a b
  let q := crossPairs a b
  decide (0 < u) && decide (a.sum + b.sum - 25 ≤ u) &&
    decide (totalPairs a b ≤ (a.sum + b.sum - 25) * 81 + 625) &&
    (affineCheck c a b || (List.range' 4 76).all (fun h =>
      let low := max 1 (27 - h)
      breakpointCheck c a b h (max low (q / u)) &&
        breakpointCheck c a b h (max low (q / u + 1))))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem wrappedRows_below24 (c : Fin 10) :
    (wrappedCases (14 + c.val)).all (wrappedRow (14 + c.val)) = true := by
  fin_cases c <;> decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_0 : (wrappedCasesAtMass 24 0).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_1 : (wrappedCasesAtMass 24 1).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_2 : (wrappedCasesAtMass 24 2).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_3 : (wrappedCasesAtMass 24 3).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_4 : (wrappedCasesAtMass 24 4).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_5 : (wrappedCasesAtMass 24 5).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_6 : (wrappedCasesAtMass 24 6).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_7 : (wrappedCasesAtMass 24 7).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_8 : (wrappedCasesAtMass 24 8).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_9 : (wrappedCasesAtMass 24 9).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_10 : (wrappedCasesAtMass 24 10).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_11 : (wrappedCasesAtMass 24 11).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_12 : (wrappedCasesAtMass 24 12).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_13 : (wrappedCasesAtMass 24 13).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_14 : (wrappedCasesAtMass 24 14).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_15 : (wrappedCasesAtMass 24 15).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_16 : (wrappedCasesAtMass 24 16).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_17 : (wrappedCasesAtMass 24 17).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_18 : (wrappedCasesAtMass 24 18).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_19 : (wrappedCasesAtMass 24 19).all (wrappedRow 24) = true := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem cap24_mass_20 : (wrappedCasesAtMass 24 20).all (wrappedRow 24) = true := by
  decide +kernel

private theorem wrappedRows_at24 (y : Fin 21) :
    (wrappedCasesAtMass 24 y.val).all (wrappedRow 24) = true := by
  fin_cases y
  · exact cap24_mass_0
  · exact cap24_mass_1
  · exact cap24_mass_2
  · exact cap24_mass_3
  · exact cap24_mass_4
  · exact cap24_mass_5
  · exact cap24_mass_6
  · exact cap24_mass_7
  · exact cap24_mass_8
  · exact cap24_mass_9
  · exact cap24_mass_10
  · exact cap24_mass_11
  · exact cap24_mass_12
  · exact cap24_mass_13
  · exact cap24_mass_14
  · exact cap24_mass_15
  · exact cap24_mass_16
  · exact cap24_mass_17
  · exact cap24_mass_18
  · exact cap24_mass_19
  · exact cap24_mass_20

private theorem wrappedRows_checked (c : Fin 11) :
    (wrappedCases (14 + c.val)).all (wrappedRow (14 + c.val)) = true := by
  by_cases hc : c.val = 10
  · rw [hc]
    change (wrappedCases 24).all (wrappedRow 24) = true
    simp only [wrappedCases, List.all_flatMap, List.all_eq_true]
    intro y hy
    have h := List.mem_range.mp hy
    exact List.all_eq_true.mp (wrappedRows_at24 ⟨y, by omega⟩)
  · exact wrappedRows_below24 ⟨c.val, by omega⟩

/-- Numerical bound for every wrapped transverse case. -/
private theorem wrapped_numeric_bound {c h k : ℕ} {a b : List ℕ}
    (hc₁ : 14 ≤ c) (hc₂ : c ≤ 24) (hab : (a, b) ∈ wrappedCases c)
    (hh : 4 ≤ h) (hk : 1 ≤ k) (hhk : 27 ≤ h + k) :
    horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      (a.sum + b.sum - 25) * (h + k) + 625 := by
  have rows := wrappedRows_checked ⟨c - 14, by omega⟩
  dsimp only at rows
  rw [show 14 + (c - 14) = c by omega] at rows
  have row := List.all_eq_true.mp rows (a, b) hab
  simp only [wrappedRow, Bool.and_eq_true, decide_eq_true_eq] at row
  obtain ⟨⟨⟨hu, hdu⟩, htotal⟩, hchecks⟩ := row
  rw [Bool.or_eq_true] at hchecks
  rcases hchecks with hAffine | hchecks
  · exact affineCheck_sound hu hdu (by omega) hAffine
  by_cases hlarge : 81 ≤ h + k
  · exact ((Nat.add_le_add_left (min_le_right _ _) _).trans
      (horizontalCap_add_crossPairs_le_totalPairs h c a b)).trans
      (htotal.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlarge) _))
  · have hhmem : h ∈ List.range' 4 76 := List.mem_range'.mpr
      ⟨h - 4, by omega, by omega⟩
    have hx := List.all_eq_true.mp hchecks h hhmem
    rw [Bool.and_eq_true] at hx
    have hlow : max 1 (27 - h) ≤ k := max_le hk (by omega)
    exact le_of_breakpoints hu hdu hlow (breakpointCheck_sound hx.1) (breakpointCheck_sound hx.2)

theorem wrapped_transverse_numeric25 {c h k : ℕ} {a b : List ℕ}
    (hc₁ : 14 ≤ c) (hc₂ : c ≤ 24)
    (ha : ∀ z ∈ a, 0 < z ∧ z ≤ 40) (hb : ∀ z ∈ b, 0 < z ∧ z ≤ 40)
    (hsa : a.Pairwise (fun x y => y ≤ x)) (hsb : b.Pairwise (fun x y => y ≤ x))
    (hm : a.sum = 56 + b.sum) (hp : partitionCost c a + partitionCost c b ≤ 4*c)
    (hspread : topSpread a + topSpread b ≤ 24)
    (hh : 4 ≤ h) (hk : 1 ≤ k) (hhk : 27 ≤ h + k) :
    min (horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b))
      (totalPairs a b) ≤ (a.sum + b.sum - 25) * (h + k) + 625 :=
  (min_le_left _ _).trans
    (wrapped_numeric_bound hc₁ hc₂
      ((wrappedCases_complete hc₁ hc₂ a b).mpr ⟨ha, hb, hsa, hsb, hm, hp, hspread⟩)
      hh hk hhk)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped
