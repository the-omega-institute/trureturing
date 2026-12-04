/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedHeadReplay
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedHeadReplay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedHeadReplay.checkHead
   digest: Head-range decomposition and small-head exclusion for wrapped rows. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open CappedAxes WrappedFibers
open private massFloor fastPartitions factoredCheck wrappedRow from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

/-- One branch of the original partition generator. Index `i` selects part `i+1`. -/
def headPartitions (c fuel mass budget i : Nat) : List (List Nat) :=
  let z := i + 1
  if capCost26 c z ≤ budget then
    (fastPartitions c fuel (mass - z) (budget - capCost26 c z) z).map (z :: ·)
  else []

/-- Run the original join and row predicate on one first-part branch. -/
def checkHead (c y i : Nat) : Bool :=
  (headPartitions c (54 + y) (55 + y) (4 * c - massFloor c y) i).all fun a =>
    let p := partitionCost c a
    let s := topSpread a
    (fastPartitions c y y (4 * c - massFloor c (55 + y)) 40).all fun b =>
      if p + partitionCost c b ≤ 4 * c ∧ s + topSpread b ≤ 25 then
        wrappedRow c (a, b)
      else true

private theorem fastPartitions_by_head {c fuel mass budget top : Nat}
    (hm : mass ≠ 0) (hb : ¬ max mass (massFloor c mass) > budget) :
    fastPartitions c (fuel + 1) mass budget top =
      (List.range (min top mass)).flatMap (headPartitions c fuel mass budget) := by
  rw [fastPartitions, ite_eq_right hm, ite_eq_right hb]
  rfl

theorem factoredCheck_of_heads {c y : Nat}
    (hf : ¬ massFloor c (55 + y) + massFloor c y > 4 * c)
    (hb : ¬ max (55 + y) (massFloor c (55 + y)) > 4 * c - massFloor c y)
    (h : (List.range 40).all (checkHead c y) = true) :
    factoredCheck c y = true := by
  have hparts :
      fastPartitions c (55 + y) (55 + y) (4 * c - massFloor c y) 40 =
        (List.range 40).flatMap (headPartitions c (54 + y) (55 + y) (4 * c - massFloor c y)) := by
    nth_rw 1 [show 55 + y = (54 + y) + 1 by omega]
    rw [fastPartitions_by_head (by omega) hb, min_eq_left (by omega : 40 ≤ 55 + y)]
  unfold factoredCheck
  rw [ite_eq_right hf, hparts, List.all_flatMap]
  exact h

theorem checkHeads_of_intervals {c y : Nat} {intervals : List (Nat × Nat)}
    (coverage : intervals.flatMap (fun (start, length) => List.range' start length) =
      List.range 40)
    (h : intervals.all (fun (start, length) => (List.range' start length).all (checkHead c y)) =
      true) :
    (List.range 40).all (checkHead c y) = true := by
  rw [← coverage, List.all_flatMap]
  exact h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open private massFloor fastPartitions from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

/-- Lower charges for mass up to 58 with all parts at most 15. -/
private def smallPartFloor (m : Nat) : Nat :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27,
     31, 34, 36, 39, 41, 42, 44, 45, 45, 48, 50, 51, 53, 54, 54, 58,
     61, 63, 66, 68, 69, 71, 72, 72, 75, 77, 78, 80, 81, 81, 85, 88,
     90, 93, 95, 96, 98, 99, 99, 102, 104, 105, 107] : Array Nat).getD m 0

private def smallPartSteps (c : Nat) : Bool :=
  (List.range 59).all fun m => (List.range (min m 15)).all fun i =>
    decide (smallPartFloor m ≤ capCost26 c (i + 1) + smallPartFloor (m - (i + 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallPartSteps_checked {c : Nat} (hc : c = 24 ∨ c = 25) :
    smallPartSteps c = true := by
  rcases hc with rfl | rfl <;> decide +kernel

private theorem smallPartFloor_step {c m z : Nat} (hc : c = 24 ∨ c = 25) (hm : m ≤ 58)
    (hz : 0 < z) (hzm : z ≤ m) (hlt : z ≤ 15) :
    smallPartFloor m ≤ capCost26 c z + smallPartFloor (m - z) := by
  have hsteps := smallPartSteps_checked hc
  unfold smallPartSteps at hsteps
  have hstep := List.all_eq_true.mp
    (List.all_eq_true.mp hsteps m (List.mem_range.mpr (by omega)))
    (z - 1) (List.mem_range.mpr (by omega))
  simpa only [show z - 1 + 1 = z by omega, decide_eq_true_eq] using hstep

/-- The checked lower charge excludes every branch of the original generator. -/
private theorem fastPartitions_nil_of_floor {c fuel mass budget top : Nat}
    (hc : c = 24 ∨ c = 25)
    (hm : mass ≤ 58) (ht : top ≤ 15) (hb : budget < smallPartFloor mass) :
    fastPartitions c fuel mass budget top = [] := by
  have nonzero {m b : Nat} (h : b < smallPartFloor m) : m ≠ 0 := by
    intro hm0
    subst m
    exact Nat.not_lt_zero _ h
  induction fuel generalizing mass budget top with
  | zero => simp only [fastPartitions, ite_eq_right (nonzero hb)]
  | succ fuel ih =>
    rw [fastPartitions, ite_eq_right (nonzero hb)]
    split
    · rfl
    · apply List.flatMap_eq_nil_iff.mpr
      intro i hi
      have hi' := List.mem_range.mp hi
      let z := i + 1
      have hzm : z ≤ mass := by dsimp [z]; omega
      have hzt : z ≤ 15 := by dsimp [z]; omega
      change (if capCost26 c z ≤ budget then
        (fastPartitions c fuel (mass - z) (budget - capCost26 c z) z).map (z :: ·)
        else []) = []
      split
      next hcost =>
        have hstep := smallPartFloor_step hc hm (Nat.succ_pos i) hzm hzt
        change smallPartFloor mass ≤ capCost26 c z + smallPartFloor (mass - z) at hstep
        rw [ih (by omega) hzt (by omega)]
        rfl
      next => rfl

theorem smallHeads_checked {c y : Nat} (hc : c = 24 ∨ c = 25) (hy : y ≤ 3)
    (hb : 4 * c - massFloor c y < smallPartFloor (55 + y)) :
    (List.range' 0 15).all (checkHead c y) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range'.mp hi
  have hz : i + 1 ≤ 15 := by omega
  have hstep := smallPartFloor_step hc (m := 55 + y) (by omega) (Nat.succ_pos i)
    (by omega) hz
  change smallPartFloor (55 + y) ≤
    capCost26 c (i + 1) + smallPartFloor (55 + y - (i + 1)) at hstep
  unfold checkHead headPartitions
  dsimp only
  split
  next hcost =>
    have htail : (4 * c - massFloor c y) - capCost26 c (i + 1) <
        smallPartFloor (55 + y - (i + 1)) := by omega
    rw [fastPartitions_nil_of_floor hc (by omega) hz htail]
    rfl
  next => rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
