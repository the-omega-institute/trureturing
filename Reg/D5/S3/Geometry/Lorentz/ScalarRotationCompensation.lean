import D5.S3.Geometry.Lorentz.ScalarRotationCompensation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! An uncorrected rotation exposes a nonzero mismatch in the kinetic Gram law. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.ScalarRotationCompensation
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.ScalarRotationCompensation

noncomputable section

private abbrev JetAngles := Fin 4 → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => JetAngles × JetAngles) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ fields => mismatch fields.1 fields.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (M : Realization signature) : Prop :=
  ∀ (angles : JetAngles × JetAngles) (coefficient : ℝ),
    let defect := M.readout () () angles
    jetLaw angles.1 angles.2 coefficient ↔ coefficient = defect

private abbrev arena : Arena := ⟨signature, law⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have erasedLaw := bad ((fun _ => 1), (fun _ => 0)) 0
  change jetLaw (fun _ => 1) (fun _ => 0) 0 ↔ (0 : ℝ) = 0 at erasedLaw
  have contradiction := (scalar_rotation_compensation ((fun _ => 1), (fun _ => 0)) 0).mp
    (erasedLaw.mpr rfl)
  norm_num [mismatch] at contradiction

def source : Registration arena (type_of% @scalar_rotation_compensation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_rotation_compensation, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), ((fun _ => 1), (fun _ => 0)), ((fun _ => 0), (fun _ => 0)), ?_⟩
    change mismatch (fun _ => 1) (fun _ => 0) ≠ mismatch (fun _ => 0) (fun _ => 0)
    norm_num [mismatch]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scalar_rotation_compensation) (Realization signature) Unit Unit where
  unitName := `ScalarRotationCompensation.scalar_rotation_compensation.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.ScalarRotationCompensation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ fields => mismatch fields.1 fields.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.ScalarRotationCompensation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.ScalarRotationCompensation
