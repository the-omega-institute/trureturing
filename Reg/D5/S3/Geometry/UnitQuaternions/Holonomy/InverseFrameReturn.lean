import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn

namespace Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame (Reference rotation)
open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature ℝ (fun _ => Reference) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ t r => independentReturn (rotation r) t) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (t : ℝ) (reference : Reference), r.readout () t reference = classReturn t (turnClass reference)

private def identityReference : Reference := (false, 0, false, false)
private def edgeReference : Reference := (true, 1, false, false)

private theorem identity_kind : turnClass identityReference = .identity := by decide +kernel
private theorem edge_kind : turnClass edgeReference = .edgeHalf := by decide +kernel

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have impossible : 0 = classReturn 0 (turnClass identityReference) := h 0 identityReference
  norm_num [identity_kind, classReturn] at impossible

private theorem native_collision_depends_on_rotation :
    independentReturn (rotation identityReference) (3/4) ≠
      independentReturn (rotation edgeReference) (3/4) := by
  rw [native_return_formula, native_return_formula, identity_kind, edge_kind]
  norm_num [classReturn]

def family : Registration arena (type_of% (@native_return_formula)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨native_return_formula, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨3/4, identityReference, edgeReference, native_collision_depends_on_rotation⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_return_formula) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn.native_return_formula.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t r => independentReturn (rotation r) t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn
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

end Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn
