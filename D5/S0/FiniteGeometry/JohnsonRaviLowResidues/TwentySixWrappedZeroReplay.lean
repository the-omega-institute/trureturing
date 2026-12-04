/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedZeroReplay
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedZeroReplay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate.wrapped_transverse_numeric26; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedZeroReplay.massZeroHead
   digest: Head decomposition for cap twenty-five at mass zero. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
import Batteries.Tactic.OpenPrivate

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open CappedAxes WrappedFibers
open private massFloor fastPartitions factoredCheck wrappedRow from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

/-- The branch of the original partition generator with leading part `i+1`. -/
def massZeroPartitions (i : Nat) : List (List Nat) :=
  let z := i + 1
  if capCost26 25 z ≤ 100 then
    (fastPartitions 25 54 (55 - z) (100 - capCost26 25 z) z).map (z :: ·)
  else []

def massZeroRow (a : List Nat) : Bool :=
  if partitionCost 25 a + partitionCost 25 [] ≤ 4 * 25 ∧
      topSpread a + topSpread [] ≤ 25 then wrappedRow 25 (a, [])
  else true

def massZeroHead (i : Nat) : Bool := (massZeroPartitions i).all massZeroRow

private theorem fastPartitions_at_55 (h₀ : 55 ≠ 0)
    (h₁ : ¬ max 55 (massFloor 25 55) > 100) :
    fastPartitions 25 55 55 100 40 = (List.range 40).flatMap massZeroPartitions := by
  change fastPartitions 25 (54 + 1) 55 100 40 = _
  rw [fastPartitions, ite_eq_right h₀, ite_eq_right h₁]
  rfl

theorem factoredCheck_massZero (h : (List.range 40).all massZeroHead = true) :
    factoredCheck 25 0 = true := by
  have hf : ¬ massFloor 25 (55 + 0) + massFloor 25 0 > 4 * 25 := by decide +kernel
  have hz : 4 * 25 - massFloor 25 0 = 100 := by decide +kernel
  have hb : fastPartitions 25 0 0 (4 * 25 - massFloor 25 (55 + 0)) 40 = [[]] := rfl
  unfold factoredCheck
  rw [ite_eq_right hf, hz, hb, fastPartitions_at_55 (by decide) (by decide +kernel)]
  simp only [List.all_flatMap, List.all_cons, List.all_nil, Bool.and_true]
  exact h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open private fastPartitions from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

/-- Lower charge for mass up to 55 when all parts are at most 15. -/
private def smallPartFloor (m : Nat) : Nat :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27,
     31, 34, 36, 39, 41, 42, 44, 45, 45, 48, 50, 51, 53, 54, 54, 58,
     61, 63, 66, 68, 69, 71, 72, 72, 75, 77, 78, 80, 81, 81, 85, 88,
     90, 93, 95, 96, 98, 99, 99, 102] : Array Nat).getD m 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallPartFloor_steps :
    (List.range 56).all (fun m => (List.range (min m 15)).all (fun i =>
      decide (smallPartFloor m ≤ capCost26 25 (i + 1) + smallPartFloor (m - (i + 1))))) = true := by
  decide +kernel

private theorem smallPartFloor_step {m z : Nat} (hm : m ≤ 55)
    (hz : 0 < z) (hzm : z ≤ m) (hlt : z ≤ 15) :
    smallPartFloor m ≤ capCost26 25 z + smallPartFloor (m - z) := by
  have hstep := List.all_eq_true.mp
    (List.all_eq_true.mp smallPartFloor_steps m (List.mem_range.mpr (by omega)))
    (z - 1) (List.mem_range.mpr (by omega))
  simpa only [show z - 1 + 1 = z by omega, decide_eq_true_eq] using hstep

/-- A checked lower bound excludes every branch of the original generator. -/
private theorem fastPartitions_nil_of_floor {fuel mass budget top : Nat}
    (hm : mass ≤ 55) (ht : top ≤ 15) (hb : budget < smallPartFloor mass) :
    fastPartitions 25 fuel mass budget top = [] := by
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
      change (if capCost26 25 z ≤ budget then
        (fastPartitions 25 fuel (mass - z) (budget - capCost26 25 z) z).map (z :: ·)
        else []) = []
      split
      next hc =>
        have hstep := smallPartFloor_step hm (Nat.succ_pos i) hzm hzt
        change smallPartFloor mass ≤ capCost26 25 z + smallPartFloor (mass - z) at hstep
        rw [ih (by omega) hzt (by omega)]
        rfl
      next => rfl

theorem massZero_smallHeads : (List.range' 0 15).all massZeroHead = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range'.mp hi
  have hz : i + 1 ≤ 15 := by omega
  have hstep := smallPartFloor_step (m := 55) (by decide) (Nat.succ_pos i) (by omega) hz
  change smallPartFloor 55 ≤ capCost26 25 (i + 1) + smallPartFloor (55 - (i + 1)) at hstep
  have h55 : 100 < smallPartFloor 55 := by decide +kernel
  unfold massZeroHead massZeroPartitions
  dsimp only
  split
  next hc =>
    rw [fastPartitions_nil_of_floor (by omega) hz (by omega)]
    rfl
  next => rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
