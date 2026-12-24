import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant.SecantUpper
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ k => -k) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (V : ℝ → ℝ) (a k : ℝ)
      (Vcont : ContinuousOn V (Set.Icc 0 1))
      (Vdiff : DifferentiableOn ℝ V (Set.Ioo 0 1))
      (upper : ∀ t ∈ Set.Ioo (0:ℝ) 1, deriv V t ≤ a - 2*k*t),
      V 1 - V 0 - a ≤ R.readout () () k
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h (fun _ => 0) 0 0 (by fun_prop)
    (by fun_prop) (by simp)
  change (0:ℝ)-0-0 ≤ -1 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(),0,1,?_⟩
  change -(0:ℝ) ≠ -1
  norm_num
def family : Registration arena (type_of% @secant_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@secant_upper,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
  Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@secant_upper) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant.secant_upper.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant.SecantUpper.family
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
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliSecant.SecantUpper
