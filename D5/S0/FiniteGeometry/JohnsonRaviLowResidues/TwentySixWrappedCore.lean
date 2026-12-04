/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCore
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCore.factoredCheck
   digest: Costed wrapped partitions, affine bounds, and factored row checks at distance twenty-six. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open CappedAxes WrappedFibers
open scoped BigOperators Classical

-- The weak wrapped charge uses the canonical rank-four profile at cap 25.
open Distance25.Wrapped (totalPairs crossPairs outsidePerShift)
open private occupancySquares horizontalBaseline foldl_min_le horizontalBaseline_le_squares
  occupancySquares_le_sum_sq lineSlope lineOffset baseline_le_line transpose_outside
  from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate

def capCost26 (c z : ℕ) : ℕ :=
  if c = 25 then profileFour z else Distance25.Wrapped.capCost25 c z

def partitionCost (c : ℕ) (xs : List ℕ) : ℕ := (xs.map (capCost26 c)).sum

private theorem occupancy_le_cost_check (c : Fin 12) (z : Fin 41) :
    z.val ≤ capCost26 (14 + c.val) z.val := by
  revert c z
  decide +kernel

private theorem occupancy_le_cost {c z : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 25) (hz : z ≤ 40) :
    z ≤ capCost26 c z := by
  have h := occupancy_le_cost_check ⟨c - 14, by omega⟩ ⟨z, by omega⟩
  dsimp only at h
  rwa [show 14 + (c - 14) = c by omega] at h

private theorem partition_mass_le_cost {c : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 25) (xs : List ℕ)
    (hx : ∀ z ∈ xs, z ≤ 40) : xs.sum ≤ partitionCost c xs := by
  induction xs with
  | nil => simp [partitionCost]
  | cons z zs ih =>
    exact Nat.add_le_add (occupancy_le_cost hlo hhi (hx z (by simp)))
      (ih fun w hw => hx w (by simp [hw]))

private abbrev partitions (c : ℕ) := WrappedPartitions.partitions (capCost26 c)

private def wrappedCasesAtMass (c y : ℕ) : List (List ℕ × List ℕ) :=
    (partitions c y y (4*c-55-y) 40).flatMap fun b =>
      if topSpread b ≤ 25 then
        ((partitions c (55+y) (55+y) (4*c-partitionCost c b) 40).filter
          (fun a => decide (topSpread a + topSpread b ≤ 25))).map (fun a => (a,b))
      else []

/-- Candidate pairs at a fixed cap. The outside shift forces the sum of the
two largest-minus-third-largest spreads to be at most 24. -/
private def wrappedCases (c : ℕ) : List (List ℕ × List ℕ) :=
  (List.range ((4*c - 55)/2 + 1)).flatMap (wrappedCasesAtMass c)

/-- On the checked cap range, the generator covers every eligible pair. -/
theorem wrappedCases_complete {c : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 25) (a b : List ℕ) :
    (a, b) ∈ wrappedCases c ↔
      (∀ z ∈ a, 0 < z ∧ z ≤ 40) ∧ (∀ z ∈ b, 0 < z ∧ z ≤ 40) ∧
      a.Pairwise (fun x y => y ≤ x) ∧ b.Pairwise (fun x y => y ≤ x) ∧
      a.sum = 55 + b.sum ∧ partitionCost c a + partitionCost c b ≤ 4*c ∧
      topSpread a + topSpread b ≤ 25 := by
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
    refine ⟨b, WrappedPartitions.partitions_complete b (fun z hz => occupancy_le_cost hlo hhi (hb z hz).2) hb hsb (by omega) (by change partitionCost c b ≤ _; omega), ?_⟩
    rw [ite_eq_left (by omega)]
    apply List.mem_map.mpr
    refine ⟨a, List.mem_filter.mpr ⟨?_, by simpa only [decide_eq_true_eq] using hspread⟩, rfl⟩
    rw [← hm]
    exact WrappedPartitions.partitions_complete a (fun z hz => occupancy_le_cost hlo hhi (ha z hz).2) ha hsa (by omega) (by change partitionCost c a ≤ _; omega)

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

private theorem horizontalCap_le_baseline (h c : ℕ) (a b : List ℕ) :
    horizontalCap h c a b ≤ horizontalBaseline h (a ++ b) :=
  foldl_min_le _ _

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
  (a.sum + b.sum - 26) * (h + k) + 676

/-- Below saturation the excess over the right side increases with k, and
above saturation it decreases. Clip both adjacent integers to the domain. -/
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

private def affineCheck (c : ℕ) (a b : List ℕ) : Bool :=
  let xs := a ++ b
  let d := a.sum + b.sum - 26
  let u := outsidePerShift c a b
  let q := crossPairs a b
  xs.any fun z =>
    let t := z + modThreeDefect z
    let l := lineSlope xs (t-1)
    let r := lineSlope xs t
    decide (d ≤ l) && decide (r ≤ d) &&
      decide (u*(t*l + lineOffset xs (t-1)) + (u-d)*q ≤ u*(d*t+676)) &&
      decide (u*(t*r + lineOffset xs t) + (u-d)*q ≤ u*(d*t+676))

private theorem affineCheck_sound {c h k : ℕ} {a b : List ℕ}
    (hu : 0 < outsidePerShift c a b)
    (hdu : a.sum+b.sum-26 ≤ outsidePerShift c a b) (hh : 1 ≤ h)
    (hcheck : affineCheck c a b = true) :
    horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      scoreTarget a b h k := by
  let xs := a ++ b
  let d := a.sum+b.sum-26
  let u := outsidePerShift c a b
  let q := crossPairs a b
  have hO : u * min (k*u) q ≤ u*(d*k) + (u-d)*q := transpose_outside hdu
  have hB : horizontalCap h c a b ≤ horizontalBaseline h xs := horizontalCap_le_baseline h c a b
  obtain ⟨z, _, hz⟩ := List.any_eq_true.mp hcheck
  let t := z + modThreeDefect z
  let l := lineSlope xs (t-1)
  let r := lineSlope xs t
  change (decide (d ≤ l) && decide (r ≤ d) &&
    decide (u*(t*l + lineOffset xs (t-1)) + (u-d)*q ≤ u*(d*t+676)) &&
    decide (u*(t*r + lineOffset xs t) + (u-d)*q ≤ u*(d*t+676))) = true at hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨hl, hr⟩, hleft⟩, hright⟩ := hz
  have hline (s o : ℕ) (hm : d*t + h*s ≤ d*h + t*s)
      (hval : u*(t*s+o) + (u-d)*q ≤ u*(d*t+676))
      (hb : horizontalBaseline h xs ≤ h*s+o) :
      horizontalCap h c a b + min (k*u) q ≤ d*(h+k)+676 := by
    have hmul := Nat.mul_le_mul_left u hm
    have hbase := Nat.mul_le_mul_left u (hB.trans hb)
    apply Nat.le_of_mul_le_mul_left _ hu
    change u*(horizontalCap h c a b + min (k*u) q) ≤ u*(d*(h+k)+676)
    simp only [Nat.mul_add] at hmul hbase hval ⊢
    omega

  change horizontalCap h c a b + min (k*u) q ≤ d*(h+k)+676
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
  decide (0 < u) && decide (a.sum + b.sum - 26 ≤ u) &&
    decide (totalPairs a b ≤ (a.sum + b.sum - 26) * 81 + 676) &&
    (affineCheck c a b || (List.range' 4 76).all (fun h =>
      let low := max 1 (28 - h)
      breakpointCheck c a b h (max low (q / u)) &&
        breakpointCheck c a b h (max low (q / u + 1))))

/-- Minimum charge candidates for unrestricted partitions with parts at most 40.
The zero and subadditive-step checks below certify the lower bound used in pruning. -/
private def massFloors : Array (Array ℕ) :=
  #[
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31, 32, 35, 36, 36, 38, 38, 36, 39, 40, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 71, 72, 74, 72, 74, 75, 75, 76, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31, 32, 35, 36, 36, 38, 38, 36, 39, 40, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 71, 72, 74, 72, 74, 75, 75, 76, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31, 32, 35, 36, 36, 37, 38, 36, 39, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 71, 72, 74, 72, 74, 75, 75, 76, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31, 32, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 71, 72, 73, 72, 74, 75, 75, 76, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31, 32, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 71, 72, 73, 72, 74, 75, 75, 76, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 31, 32, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 71, 72, 73, 72, 74, 75, 75, 76, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 32, 35, 35, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 70, 72, 73, 72, 74, 75, 75, 76, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 33, 35, 36, 37, 37, 36, 38, 39, 39, 40, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 69, 70, 73, 72, 74, 75, 75, 76, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 34, 36, 36, 37, 36, 38, 39, 39, 39, 40, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 69, 69, 70, 71, 72, 74, 75, 75, 75, 76, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 34, 36, 35, 36, 38, 38, 39, 39, 38, 39, 39, 38, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 61, 63, 64, 64, 63, 65, 66, 66, 67, 67, 69, 70, 70, 71, 74, 74, 75, 75, 74, 75, 75, 74, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 58, 57, 57, 56, 54, 57, 59, 60, 62, 63, 63, 64, 64, 63, 65, 66, 66, 67, 70, 72, 73, 73, 72, 74, 75, 75, 76, 78],
    #[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29, 30, 30, 31, 31, 30, 30, 29, 27, 30, 32, 33, 35, 36, 36, 37, 37, 36, 38, 39, 39, 40, 44, 47, 49, 52, 54, 55, 57, 57, 58, 58, 57, 57, 56, 54, 57, 59, 60, 62, 63, 63, 64, 64, 63, 65, 66, 66, 67, 70, 72, 73, 73, 72, 74, 75, 75, 76, 78]
  ]
private def massFloor (c m : ℕ) : ℕ := (massFloors.getD (c - 14) #[]).getD m 0

private def floorRow (c : ℕ) : Bool :=
  decide (massFloor c 0 = 0) &&
  (List.range 78).all fun m =>
    (List.range (min m 40)).all fun i =>
      let z := i + 1
      decide (massFloor c m ≤ capCost26 c z + massFloor c (m - z))

/-- Enumerate one side only within the budget left by the other side's floor.
The floor test at each recursive step also prunes infeasible tails. -/
private def fastPartitions (c : ℕ) : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, mass, _, _ => if mass = 0 then [[]] else []
  | fuel + 1, mass, budget, top =>
    if mass = 0 then [[]]
    else if max mass (massFloor c mass) > budget then []
    else (List.range (min top mass)).flatMap fun i =>
      let z := i + 1
      if capCost26 c z ≤ budget then
        (fastPartitions c fuel (mass - z) (budget - capCost26 c z) z).map (z :: ·)
      else []

/-- Check each partition list against a common budget once, then join on
the two exact charges and spreads. -/
private def factoredCheck (c y : ℕ) : Bool :=
  let x := 55 + y
  if massFloor c x + massFloor c y > 4 * c then true
  else
    let as := fastPartitions c x x (4 * c - massFloor c y) 40
    let bs := fastPartitions c y y (4 * c - massFloor c x) 40
    as.all fun a =>
      let p := partitionCost c a
      let s := topSpread a
      bs.all fun b =>
        if p + partitionCost c b ≤ 4 * c ∧ s + topSpread b ≤ 25 then
          wrappedRow c (a, b)
        else true

/-- Every mass in the tail has combined lower charge above the budget. -/
private def tailCheck (c first : ℕ) : Bool :=
  (List.range' first ((4 * c - 55) / 2 + 1 - first)).all fun y =>
    decide (4 * c < massFloor c (55 + y) + massFloor c y)


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
