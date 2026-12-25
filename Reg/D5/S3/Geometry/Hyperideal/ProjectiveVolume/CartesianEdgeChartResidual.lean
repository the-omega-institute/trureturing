import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual.PolarPairing
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeVolume Real
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev Params := Σ _ : ℝ, Σ _ : ℝ, ℝ
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ w b => scale w.2.1 w.2.2 * sinh (w.1-b)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ z x y b : ℝ, lorentz (point z x y) (polar b) =
      V.readout () ⟨z,x,y⟩ b
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 0 0 0
  change lorentz (point 1 0 0) (polar 0)=0 at hc
  have he := actual_polar_pairing 1 0 0 0
  rw [hc] at he
  have hh : 0 < scale 0 0 * sinh (1-0) :=
    mul_pos (by simp [scale]) (Real.sinh_pos_iff.mpr (by norm_num))
  linarith
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨1,0,0⟩,0,1,?_⟩
  change scale 0 0 * sinh (1-0) ≠ scale 0 0 * sinh (1-1)
  have hh : 0 < scale 0 0 * sinh (1-0) :=
    mul_pos (by simp [scale]) (Real.sinh_pos_iff.mpr (by norm_num))
  simpa using hh.ne'
def family : Registration arena (type_of% @actual_polar_pairing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_polar_pairing,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@actual_polar_pairing) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual.actual_polar_pairing.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual.PolarPairing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body","body","body","body","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual.PolarPairing
