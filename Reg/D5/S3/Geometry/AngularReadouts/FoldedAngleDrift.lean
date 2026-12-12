import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.AngularReadouts.FoldedAngleDrift
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Reg.D5.S3.Geometry.AngularReadouts.FoldedAngleDrift

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.AngularReadouts.FoldedAngleDrift
open _root_.Reg.Support LeanInformationAudit

abbrev gapReading := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization gapReading := realize gapReading (fun _ _ gap => |gap|) (fun e => nomatch e)

def erased : Realization gapReading := realize gapReading (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence gapReading measured := by
  intro _
  exact ⟨(),0,1,by change |(0:ℝ)| ≠ |(1:ℝ)|; norm_num⟩

abbrev driftArena : Arena where
  signature := gapReading
  Law observer := ∀ (m g ν r : ℝ) (_hν : 0 ≤ ν) (_hr : 0 ≤ r),
    IsLeast
      {z : ℝ | ∃ d e₁ e₂ : ℝ,
        |d| ≤ 2*ν ∧ |e₁| ≤ 2*r ∧ |e₂| ≤ 2*r ∧
          z = max |(m+d)+g/2+e₁| |(m+d)-g/2+e₂|}
      (max 0 (observer.readout () () g / 2+max 0 (|m|-2*ν)-2*r))

private theorem erased_fails : ¬ driftArena.Law erased := by
  intro law
  have witness := (law 0 2 0 0 (by norm_num) (by norm_num)).1
  rcases witness with ⟨v,a,b,hv,ha,hb,heq⟩
  have hv' : v = 0 := by simpa using hv
  have ha' : a = 0 := by simpa using ha
  have hb' : b = 0 := by simpa using hb
  subst v a b
  norm_num [erased, realize] at heq

def registrationEvidence : Registration driftArena (type_of% (@commonOffset_sideError_minimum)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@commonOffset_sideError_minimum, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity driftArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@commonOffset_sideError_minimum) (Realization gapReading) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.FoldedAngleDrift.commonOffset_sideError_minimum.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.FoldedAngleDrift.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨driftArena⟩
  objectArena := .source ⟨driftArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source driftArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some measured
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.FoldedAngleDrift
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg","arg","fn","arg","fn","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.AngularReadouts.FoldedAngleDrift
