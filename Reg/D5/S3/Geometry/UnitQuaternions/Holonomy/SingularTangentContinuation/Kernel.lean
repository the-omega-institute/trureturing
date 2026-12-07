import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel

namespace Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature Unit (fun _ => Frame) (fun _ => Frame)

private def actual : Realization signature :=
  realize signature (fun _ _ A => singularRead A) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ A : Frame, r.readout () () A = 0 ↔ InKernel A

private theorem identity_outside_kernel : ¬ InKernel (1 : Frame) := by
  intro h
  have e := h.1 0
  norm_num at e

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  exact identity_outside_kernel ((h 1).1 rfl)

private theorem actual_distinguishes_identity :
    singularRead (1 : Frame) ≠ singularRead (0 : Frame) := by
  intro h
  have hzero : singularRead (0 : Frame) = 0 := by
    change readLinear 0 = 0
    exact map_zero _
  exact identity_outside_kernel ((read_eq_zero_iff 1).1 (h.trans hzero))

def family : Registration arena (type_of% (@read_eq_zero_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨read_eq_zero_iff, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 1, 0, actual_distinguishes_identity⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@read_eq_zero_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel.read_eq_zero_iff.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => singularRead A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel
