import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Analytic.Parity.MoebiusOddFloor
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Source-bound registration for the second ramp in the integrated parity identity. -/

namespace Reg.D5.S3.Weil.Analytic.Parity.MoebiusOddFloor

open Finset ArithmeticFunction LeanInformationAudit MeasureTheory
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Analytic.Parity

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ width height => min width (max 0 (height - Real.log 2)))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ height width : ℝ, 0 ≤ width →
    (∑ n ∈ Finset.Ioc 0 ⌊Real.exp height⌋₊, (moebius n : ℝ) *
      ∫ u in Set.Ioc 0 width, (↑(⌊Real.exp (height - u) / (n : ℝ)⌋₊ % 2) : ℝ)) =
      min width (max 0 height) - 2 * R.readout () width height

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let height := Real.log 2 + 1
  have hshift : height - Real.log 2 = 1 := by dsimp [height]; ring
  have he := (sum_moebius_integrated_odd_floor height 1 (by norm_num)).symm.trans
    (h height 1 (by norm_num))
  change min 1 (max 0 height) - 2 * min 1 (max 0 (height - Real.log 2)) =
    min 1 (max 0 height) - 2 * 0 at he
  rw [hshift] at he
  norm_num at he

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, Real.log 2, Real.log 2 + 1, ?_⟩
  have hshift : Real.log 2 + 1 - Real.log 2 = 1 := by ring
  norm_num [actual, realize, hshift]

def source_registration : Registration arena (type_of% @sum_moebius_integrated_odd_floor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_moebius_integrated_odd_floor, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_moebius_integrated_odd_floor) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.Parity.sum_moebius_integrated_odd_floor.__information_unit
  realizationName := `Reg.D5.S3.Weil.Analytic.Parity.MoebiusOddFloor.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ width height => min width (max 0 (height - Real.log 2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.Parity.MoebiusOddFloor
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Weil.Analytic.Parity.MoebiusOddFloor
