import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame

namespace Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel (Frame)
open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature ℝ (fun _ => Frame) (fun _ => Frame)

private def actual : Realization signature :=
  realize signature (fun _ g A => pooledResponse g A) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : ℝ) (A : Frame), r.readout () g A =
    scalarPart A + ((1+g)/2) • traceFreeDiagonal A + ((2+g)/3) • skewPart A +
      ((1+2*g)/3) • symmetricOffDiagonal A

private theorem unitVisibility (A : Frame) : pooledResponse 1 A = A := by
  norm_num [pooledResponse]

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have relation := (h 1 (1 : Frame)).trans (pooled_response_decomposition 1 1).symm
  change (0 : Frame) = pooledResponse 1 1 at relation
  rw [unitVisibility] at relation
  exact zero_ne_one relation

private theorem depends_on_frame : pooledResponse 1 (1 : Frame) ≠ pooledResponse 1 0 := by
  rw [unitVisibility, unitVisibility]
  exact one_ne_zero

def family : Registration arena (type_of% (@pooled_response_decomposition)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pooled_response_decomposition, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨1, 1, 0, depends_on_frame⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pooled_response_decomposition) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame.pooled_response_decomposition.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ g A => pooledResponse g A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrame
