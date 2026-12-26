import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality.CovolDerivative
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : (ℝ → ℝ), ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ p x => p.1 p.2*x) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (V theta length : ℝ → ℝ) (t dtheta dlength : ℝ)
      (hv : HasDerivAt V (-(length t*dtheta)/2) t)
      (hθ : HasDerivAt theta dtheta t) (hl : HasDerivAt length dlength t),
      HasDerivAt (fun x => covol (V x) (theta x) (length x)) (R.readout () ⟨theta,t⟩ dlength) t
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hv : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 0 := hasDerivAt_const _ _
  have hc := h (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0 0
    (by simpa using hv) hv hv
  have hd : HasDerivAt (fun _ : ℝ => (0:ℝ)) 1 0 := by
    simpa [rejected,covol,realize] using hc
  have he := hd.unique hv
  norm_num at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨fun _ => 1,0⟩,0,1,?_⟩
  change (1:ℝ)*0 ≠ 1*1
  norm_num
def family : Registration arena (type_of% @covol_hasDerivAt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@covol_hasDerivAt,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
  Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@covol_hasDerivAt) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality.covol_hasDerivAt.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality.CovolDerivative.family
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
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality
    definition := none
    coordinates := #[1,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality.CovolDerivative
