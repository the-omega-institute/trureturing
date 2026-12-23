import D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the uncertainty law in the two-clock Wick cost. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ c => compatible c) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let law : ℝ → ℝ → ℝ → ℝ → Prop := R.readout () ()
    ∀ (c k : ℝ), 0 < c →
      (∀ (x y z : ℝ), law c x y z →
        4*c^2*k^2 ≤ cost c k x y z ∧
        (cost c k x y z = 4*c^2*k^2 ↔ optimal c k x y z)) ∧
      (∃ x y z : ℝ, law c x y z ∧ cost c k x y z = 4*c^2*k^2)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbound := ((h 1 0 (by norm_num)).1 0 0 0 trivial).1
  norm_num [cost, shearCost] at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have hlaw : compatible 0 0 0 0 = compatible 1 0 0 0 :=
    congrFun (congrFun (congrFun heq 0) 0) 0
  have hzero : compatible 0 0 0 0 := by norm_num [compatible]
  have hone := (hlaw.mp hzero).2.2
  norm_num at hone

def source : Registration arena (type_of% @two_clock_cost) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_clock_cost, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_clock_cost) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``two_clock_cost "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => compatible c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost
