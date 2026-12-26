import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.FourierCircuit.MatchedParityCompletion
import Mathlib.Tactic.NormNum

/-! Literal matching on the third null-axis coordinate, not a theorem truth flag. -/
namespace Reg.D5.S3.Quantum.FourierCircuit.MatchedParityCompletion
open _root_.D5.S3.Quantum.FourierCircuit.MatchedParityCompletion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity
open Matrix
noncomputable section
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => Fin 4 → ℝ) (fun _ => Fin 4 → ℝ)

private def actual : Realization sig :=
  realize sig (fun _ e w => signedMatch e w) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ w => w) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (e s : ℝ) (u v w : Fin 4 → ℝ)
    (_he : e^2=1) (_hs : s^2=1)
    (_hu0 : u 0 ≠ 0) (_hv0 : v 0 ≠ 0)
    (_hu : signedMatch e u = s • u) (_hv : signedMatch e v = s • v)
    (_huv : u ⬝ᵥ v = 0) (_huw : u ⬝ᵥ w = 0) (_hvw : v ⬝ᵥ w = 0),
    R.readout () e w = (-s) • w

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let u : Fin 4 → ℝ := ![1,1,1,1]
  let v : Fin 4 → ℝ := ![1,1,-1,-1]
  let w : Fin 4 → ℝ := ![1,-1,0,0]
  have hu : signedMatch 1 u = (1 : ℝ) • u := by
    funext i
    fin_cases i <;> norm_num [signedMatch,u]
  have hv : signedMatch 1 v = (1 : ℝ) • v := by
    funext i
    fin_cases i <;> norm_num [signedMatch,v]
  have huv : u ⬝ᵥ v = 0 := by norm_num [u,v,dotProduct,Fin.sum_univ_four]
  have huw : u ⬝ᵥ w = 0 := by norm_num [u,w,dotProduct,Fin.sum_univ_four]
  have hvw : v ⬝ᵥ w = 0 := by norm_num [v,w,dotProduct,Fin.sum_univ_four]
  have hz := h 1 1 u v w (by norm_num) (by norm_num) (by norm_num [u])
    (by norm_num [v]) hu hv huv huw hvw
  change w = (-1:ℝ) • w at hz
  have hh := congrFun hz 0
  norm_num [w] at hh

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(1:ℝ), (0 : Fin 4 → ℝ), (![1,-1,0,0] : Fin 4 → ℝ), ?_⟩
  change signedMatch 1 0 ≠ signedMatch 1 ![1,-1,0,0]
  intro h
  have hz := congrFun h 0
  norm_num [signedMatch] at hz

def family : Registration arena (type_of% @common_signed_match_third_axis) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@common_signed_match_third_axis,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@common_signed_match_third_axis) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.FourierCircuit.MatchedParityCompletion.common_signed_match_third_axis.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.MatchedParityCompletion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ e w => signedMatch e w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.MatchedParityCompletion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end
end Reg.D5.S3.Quantum.FourierCircuit.MatchedParityCompletion
