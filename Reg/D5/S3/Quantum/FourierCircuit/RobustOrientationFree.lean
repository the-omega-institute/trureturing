import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.FourierCircuit.RobustOrientationFree
import Mathlib.Tactic.NormNum

/-! Source-bound AMGM readout: the actual square-root factor, not the Bell theorem. -/
namespace Reg.D5.S3.Quantum.FourierCircuit.RobustOrientationFree
open _root_.D5.S3.Quantum.FourierCircuit.RobustOrientationFree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ b => Real.sqrt (1+b)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b : ℝ) (_ha : 0≤1+a) (_hb : 0≤1+b),
    Real.sqrt (1+a)*R.readout () a b ≤ 1+(a+b)/2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0 0 (by norm_num) (by norm_num)
  change Real.sqrt (1+0)*2 ≤ 1+(0+0)/2 at h0
  norm_num at h0

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(0:ℝ), (0:ℝ), (3:ℝ), ?_⟩
  change Real.sqrt (1+0) ≠ Real.sqrt (1+3)
  intro h
  have h2 := congrArg (fun x : ℝ => x^2) h
  rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)] at h2
  norm_num at h2

def family : Registration arena (type_of% @upper_amgm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@upper_amgm,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@upper_amgm) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.FourierCircuit.RobustOrientationFree.upper_amgm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.RobustOrientationFree.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ b => Real.sqrt (1+b)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.RobustOrientationFree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end
end Reg.D5.S3.Quantum.FourierCircuit.RobustOrientationFree
