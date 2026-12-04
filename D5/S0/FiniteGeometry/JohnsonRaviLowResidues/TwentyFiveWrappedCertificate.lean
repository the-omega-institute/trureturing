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

/-- At cap 24 the wrapped charge agrees with the rank-four profile on minority
occupancies. At other caps it uses the earlier cap-specific profile. -/
def capCost25 (c z : ℕ) : ℕ :=
  if c = 24 then cap24Costs.getD z 0 else capCost c z

attribute [local instance] submoduleFintype

private theorem cap24_edit_budget {n : ℕ} (B : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent F f) :
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    let e := (coordinates H).toAddEquiv
    (∑ w, capCost25 24 (productFiber e (B \ C) w).card) +
      (∑ w, capCost25 24 (productFiber e (C \ B) w).card) ≤
      ∑ i, (B.card - shiftCount B (f i)) := by
  intro H C e
  have hsame : ∀ z : Fin 41, capCost25 24 z.val = profileFour z.val := by decide +kernel
  obtain ⟨hloc, hsum⟩ := rankFour_edit_fiber_profile B f hf
  have hx : ∀ w, capCost25 24 (productFiber e (B \ C) w).card =
      profileFour (productFiber e (B \ C) w).card := by
    intro w
    have hc : (productFiber e (B \ C) w).card + (productFiber e (C \ B) w).card ≤ 40 :=
      (hloc w).2.1
    exact hsame ⟨(productFiber e (B \ C) w).card,
      Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans hc)⟩
  have hy : ∀ w, capCost25 24 (productFiber e (C \ B) w).card =
      profileFour (productFiber e (C \ B) w).card := by
    intro w
    have hc : (productFiber e (B \ C) w).card + (productFiber e (C \ B) w).card ≤ 40 :=
      (hloc w).2.1
    exact hsame ⟨(productFiber e (C \ B) w).card,
      Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans hc)⟩
  simp_rw [hx, hy]
  exact hsum

/-- The earlier edit profiles pay the wrapped charges for both signs. -/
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
    exact cap24_edit_budget B f hf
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

private def wrappedCasesAtMass (c y : ℕ) : List (List ℕ × List ℕ) :=
    (WrappedPartitions.partitions (capCost25 c) y y (4*c-56-y) 40).flatMap fun b =>
      if topSpread b ≤ 24 then
        ((WrappedPartitions.partitions (capCost25 c) (56+y) (56+y) (4*c-partitionCost c b) 40).filter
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
    unfold wrappedCasesAtMass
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
    exact WrappedPartitions.le_of_breakpoints hu hdu hlow (breakpointCheck_sound hx.1) (breakpointCheck_sound hx.2)

theorem wrapped_transverse_numeric25 {c h k : ℕ} {a b : List ℕ}
    (hc₁ : 14 ≤ c) (hc₂ : c ≤ 24)
    (ha : ∀ z ∈ a, 0 < z ∧ z ≤ 40) (hb : ∀ z ∈ b, 0 < z ∧ z ≤ 40)
    (hsa : a.Pairwise (fun x y => y ≤ x)) (hsb : b.Pairwise (fun x y => y ≤ x))
    (hm : a.sum = 56 + b.sum) (hp : partitionCost c a + partitionCost c b ≤ 4*c)
    (hspread : topSpread a + topSpread b ≤ 24)
    (hh : 4 ≤ h) (hk : 1 ≤ k) (hhk : 27 ≤ h + k) :
    horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      (a.sum + b.sum - 25) * (h + k) + 625 :=
  wrapped_numeric_bound hc₁ hc₂
    ((wrappedCases_complete hc₁ hc₂ a b).mpr ⟨ha, hb, hsa, hsb, hm, hp, hspread⟩)
    hh hk hhk

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped
