import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows14To19
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues (topSpread)
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped (crossPairs outsidePerShift totalPairs)
open private smallPartFloor fastPartitions_by_head from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
private theorem onePart {fuel mass z : Nat} (hz : 0 < z) (hm : z ≤ mass)
    (hb : capCost26 27 z = 0) (hmax : max mass (massFloor 27 mass) ≤ 108)
    {xs : List Nat} (hxs : xs ∈ fastPartitions 27 fuel (mass - z) 108 z) :
    z :: xs ∈ fastPartitions 27 (fuel + 1) mass 108 z := by
  rw [fastPartitions, ite_eq_right (by omega), ite_eq_right (by omega)]
  refine List.mem_flatMap.mpr ⟨z-1, List.mem_range.mpr (by omega), ?_⟩
  have hstep : z - 1 + 1 = z := by omega
  simp only [hstep, hb, Nat.zero_le, ite_true, Nat.sub_zero]
  exact List.mem_map.mpr ⟨xs, hxs, rfl⟩

private theorem smallRow : [15, 15, 10] ∈ fastPartitions 27 54 40 108 15 := by
  apply onePart (by decide) (by decide) (by decide) (by decide)
  change [15, 10] ∈ fastPartitions 27 53 25 108 15
  apply onePart (by decide) (by decide) (by decide) (by decide)
  change [10] ∈ fastPartitions 27 52 10 108 15
  rw [fastPartitions, ite_eq_right (by decide), ite_eq_right (by decide)]
  refine List.mem_flatMap.mpr ⟨9, List.mem_range.mpr (by decide), ?_⟩
  change [10] ∈ (fastPartitions 27 51 0 108 10).map (10 :: ·)
  exact List.mem_map.mpr ⟨[], by change [] ∈ [[]]; simp, rfl⟩

set_option maxRecDepth 3000 in
private theorem headBad : checkHead 27 0 14 ≠ true := by
  intro h
  have hpart : [15, 15, 15, 10] ∈ headPartitions 27 54 55 108 14 := by
    change [15, 15, 15, 10] ∈ (fastPartitions 27 54 40 108 15).map (15 :: ·)
    exact List.mem_map.mpr ⟨_, smallRow, rfl⟩
  unfold checkHead at h
  have hrow := List.all_eq_true.mp h [15, 15, 15, 10] hpart
  change (if partitionCost 27 [15,15,15,10] + partitionCost 27 [] ≤ 108 ∧
    topSpread [15,15,15,10] + topSpread [] ≤ 25 then wrappedRow 27 ([15,15,15,10], []) else true)
      = true at hrow
  rw [ite_eq_left (by decide +kernel)] at hrow
  exact (by decide +kernel : wrappedRow 27 ([15,15,15,10], []) ≠ true) hrow

private theorem factoredEqHeads {c y : Nat}
    (hf : ¬ massFloor c (55 + y) + massFloor c y > 4 * c)
    (hb : ¬ max (55 + y) (massFloor c (55 + y)) > 4 * c - massFloor c y) :
    factoredCheck c y = (List.range 40).all (checkHead c y) := by
  have hparts :
      fastPartitions c (55 + y) (55 + y) (4 * c - massFloor c y) 40 =
        (List.range 40).flatMap (headPartitions c (54 + y) (55 + y) (4 * c - massFloor c y)) := by
    nth_rw 1 [show 55 + y = (54 + y) + 1 by omega]
    rw [fastPartitions_by_head (by omega) hb, min_eq_left (by omega : 40 ≤ 55 + y)]
  unfold factoredCheck
  rw [ite_eq_right hf, hparts, List.all_flatMap]
  rfl


private theorem factoredBad : factoredCheck 27 0 ≠ true := by
  rw [factoredEqHeads (by decide) (by decide)]
  intro h
  exact headBad (List.all_eq_true.mp h 14 (List.mem_range.mpr (by decide)))

namespace FactoredCheckOfHeads

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => ℕ) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ y c => factoredCheck c y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c y : Nat}
    (_hf : ¬ massFloor c (55 + y) + massFloor c y > 4 * c)
    (_hb : ¬ max (55 + y) (massFloor c (55 + y)) > 4 * c - massFloor c y)
    (_h : (List.range 40).all (checkHead c y) = true),
    R.readout () y c = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hheads : (List.range 40).all (checkHead 17 0) = true :=
    (factoredEqHeads (by decide) (by decide)).symm.trans check_17_0
  exact Bool.false_ne_true (@h 17 0 (by decide) (by decide) hheads)

set_option maxRecDepth 3000 in
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 27, 0, ?_⟩
  intro heq
  have h : factoredCheck 27 0 = factoredCheck 0 0 := heq
  exact factoredBad (h.trans (by decide +kernel))

def family : Registration arena (type_of% (@factoredCheck_of_heads)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@factoredCheck_of_heads, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@factoredCheck_of_heads) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.factoredCheck_of_heads.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay.FactoredCheckOfHeads.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ y c => factoredCheck c y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FactoredCheckOfHeads

namespace CheckHeadsOfIntervals

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => ℕ) (fun _ => ℕ → Bool)

def actual : Realization signature :=
  realize signature (fun _ y c => checkHead c y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c y : Nat} {intervals : List (Nat × Nat)}
    (_coverage : intervals.flatMap (fun (start, length) => List.range' start length) =
      List.range 40)
    (_h : intervals.all (fun (start, length) =>
      (List.range' start length).all (checkHead c y)) = true),
    (List.range 40).all (R.readout () y c) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 0 0 [(0, 40)] (by decide +kernel) (by decide +kernel)
  exact Bool.false_ne_true bad

set_option maxRecDepth 3000 in
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 27, 0, ?_⟩
  intro heq
  have h : checkHead 27 0 14 = checkHead 0 0 14 := congrFun heq 14
  exact headBad (h.trans (by decide +kernel))

def family : Registration arena (type_of% (@checkHeads_of_intervals)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checkHeads_of_intervals, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checkHeads_of_intervals) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.checkHeads_of_intervals.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay.CheckHeadsOfIntervals.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ y c => checkHead c y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CheckHeadsOfIntervals

namespace SmallHeadsChecked

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => ℕ) (fun _ => ℕ → Bool)

def actual : Realization signature :=
  realize signature (fun _ y c => checkHead c y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c y : Nat} (_hc : c = 24 ∨ c = 25) (_hy : y ≤ 3)
    (_hb : 4 * c - massFloor c y < smallPartFloor (55 + y)),
    (List.range' 0 15).all (R.readout () y c) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 25 0 (Or.inr rfl) (by decide) (by decide +kernel)
  exact Bool.false_ne_true bad

set_option maxRecDepth 3000 in
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 27, 0, ?_⟩
  intro heq
  have h : checkHead 27 0 14 = checkHead 0 0 14 := congrFun heq 14
  exact headBad (h.trans (by decide +kernel))

def family : Registration arena (type_of% (@smallHeads_checked)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@smallHeads_checked, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@smallHeads_checked) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.smallHeads_checked.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay.SmallHeadsChecked.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ y c => checkHead c y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SmallHeadsChecked

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedHeadReplay
