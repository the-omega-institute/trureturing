import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Recurrence.Asymptotic.McGarveyA135422
import Reg.Support.SingleDependentReadout

/-! The readout observes convergence of the source quotient at the stated real limit. -/

namespace Reg.D5.S1.Recurrence.Asymptotic.McGarveyA135422

open _root_.D5.S1.Recurrence.Asymptotic.McGarveyA135422
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ → ℝ)
    (fun _ => Filter ℝ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ f => Tendsto f atTop) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law Q := Q.readout () () (fun n => Real.goldenRatio ^
    (Real.goldenRatio ^ ((n : ℝ) - exponentShift)) / (sequence n : ℝ)) (𝓝 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), fun _ => 1, fun _ => 0, ?_⟩
  intro h
  have he := congrFun h (𝓝 (1 : ℝ))
  change Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) =
    Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) at he
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := he.mp tendsto_const_nhds
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (tendsto_nhds_unique tendsto_const_nhds hzero)

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Asymptotic.McGarveyA135422.result.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Asymptotic.McGarveyA135422.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => Tendsto f atTop) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Asymptotic.McGarveyA135422
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Recurrence.Asymptotic.McGarveyA135422
