import D5.S3.Combinatorics.Polycubes.ChairTile64Step
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Registration audit for the guarded ChairTile64 voxel readout. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.ChairTile64Step

open _root_.ChairTile64Step
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (BitVec 64)
    (fun _ => BitVec 64) (fun _ => BitVec 64)

private def actual : Realization signature :=
  realize signature (fun _ wall field => step wall field) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (wall field : BitVec 64) (i : Fin 64),
    (R.readout () wall field).getLsbD i.val = voxelStep wall field i

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (by decide : (0 : BitVec 64).getLsbD 0 ≠ voxelStep 0 1 0) (h 0 1 0)

def family : Registration arena (type_of% read_step) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨read_step, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro role
    cases role
    exact ⟨0, 0, 1, by decide⟩

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      read_step (Realization signature) Unit Unit where
  unitName := `ChairTile64Step.read_step.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ChairTile64Step.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ wall field => step wall field) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ChairTile64Step
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.ChairTile64Step
