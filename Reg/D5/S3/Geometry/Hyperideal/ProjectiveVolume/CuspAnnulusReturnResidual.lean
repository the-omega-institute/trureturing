import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual.ReturnMetric
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.ZeroAngleCuspAnnulus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => LorentzPoint) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ n p => 1+4*(n:ℝ)^2*(q p)^2) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ s : ℝ, s^2=1 → ∀ (n : ℕ) (p : LorentzPoint), lor p p = -1 →
      -lor p ((cuspPair s)^[n] p) = V.readout () n p
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 (by norm_num) 0 ⟨1,0,0,0⟩ (by norm_num [lor])
  change -lor ⟨1,0,0,0⟩ ⟨1,0,0,0⟩=0 at hc
  norm_num [lor] at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨1,⟨1,0,0,0⟩,⟨5/4,3/4,0,0⟩,?_⟩
  change 1+4*((1:ℕ):ℝ)^2*(q ⟨1,0,0,0⟩)^2 ≠ 1+4*((1:ℕ):ℝ)^2*(q ⟨5/4,3/4,0,0⟩)^2
  norm_num [q,screenCoordinates]
def family : Registration arena (type_of% @cusp_return_hyperbolic_cosine) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cusp_return_hyperbolic_cosine,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@cusp_return_hyperbolic_cosine) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual.cusp_return_hyperbolic_cosine.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual.ReturnMetric.family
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
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body","body","body","body","body","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual.ReturnMetric
