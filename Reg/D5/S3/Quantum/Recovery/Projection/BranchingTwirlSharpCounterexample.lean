import D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample.UpperFactor
open _root_.BranchingCounterexample
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ e p => coeff e*(p-pivot e)^2) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ {e : ℝ}, 6*e^2-2*e-1=0 → ∀ p : ℝ,
    (first e p+e)*(second e p+e)-p*(second e p+e)-(1-p)*(first e p+e) =
      V.readout () e p
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h err_root (pivot err)
  change (first err (pivot err)+err)*(second err (pivot err)+err)-
    pivot err*(second err (pivot err)+err)-(1-pivot err)*(first err (pivot err)+err)=1 at hc
  rw [upper_factor err_root] at hc
  simp at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨err,pivot err,pivot err+1,?_⟩
  change coeff err*(pivot err-pivot err)^2 ≠
    coeff err*(pivot err+1-pivot err)^2
  have hc := coeff_pos err_interval.1 err_interval.2
  have h : pivot err+1-pivot err = 1 := by ring
  rw [h]
  simp
  exact hc.ne
def family : Registration arena (type_of% @_root_.BranchingCounterexample.upper_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.BranchingCounterexample.upper_factor,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.BranchingCounterexample.upper_factor) (Realization sig) Unit Unit where
  unitName := `BranchingCounterexample.upper_factor.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample.UpperFactor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ e p => coeff e*(p-pivot e)^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample.UpperFactor

namespace Reg.D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample.UpperBound
open _root_.BranchingCounterexample
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ e p => p/(first e p+e)+(1-p)/(second e p+e)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 2) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ {e : ℝ}, 6*e^2-2*e-1=0 → 3/5 < e → e < 61/100 →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → V.readout () e p ≤ 1
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h err_root err_interval.1 err_interval.2 0 (by norm_num) (by norm_num)
  change (2:ℝ) ≤ 1 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨err,0,pivot err,?_⟩
  change 0/(first err 0+err)+(1-0)/(second err 0+err) ≠
    pivot err/(first err (pivot err)+err)+(1-pivot err)/(second err (pivot err)+err)
  have hat := scalar_upper_attained err_root err_interval.1 err_interval.2
  dsimp only at hat
  rw [hat]
  have hd : 1 < second err 0+err := by
    unfold second weight
    have he := err_interval.1
    linarith
  simp only [zero_div, zero_add, sub_zero]
  exact ((div_lt_one (by linarith : 0 < second err 0+err)).2 hd).ne
def family : Registration arena (type_of% @_root_.BranchingCounterexample.scalar_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.BranchingCounterexample.scalar_upper,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.BranchingCounterexample.scalar_upper) (Realization sig) Unit Unit where
  unitName := `BranchingCounterexample.scalar_upper.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample.UpperBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ e p => p/(first e p+e)+(1-p)/(second e p+e)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.BranchingTwirlSharpCounterexample.UpperBound

end
