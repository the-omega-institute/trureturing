import D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport

open _root_.D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

abbrev turnSignature := signature Unit (fun _ => List Bool) (fun _ => ℕ)

def cyclicCount : Realization turnSignature :=
  realize turnSignature (fun _ _ word => cyclicRightTurns (wordEdges word)) (fun e => nomatch e)

def erasedCount : Realization turnSignature :=
  realize turnSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev turnArena : Arena where
  signature := turnSignature
  Law R := ∀ word : List Bool,
    NativeWalk p p (wordEdges word) ∧
    (wordEdges word).length = 8 * word.length ∧
    signedSpin (wordEdges word) = H ^ word.length ∧
    R.readout () () word = word.length + word.count true

private theorem erased_fails : ¬ turnArena.Law erasedCount := by
  intro h
  have count := (h [false]).2.2.2
  change (0 : ℕ) = 1 at count
  exact Nat.zero_ne_one count

private theorem count_depends : ObservationalDependence turnSignature cyclicCount := by
  intro _
  refine ⟨(), [false], [true], ?_⟩
  change cyclicRightTurns (wordEdges [false]) ≠ cyclicRightTurns (wordEdges [true])
  rw [(word_correctness [false]).2.2.2, (word_correctness [true]).2.2.2]
  decide

def turnEvidence : Registration turnArena (type_of% @word_correctness) where
  actual := cyclicCount
  bridge := Iff.rfl
  variation := ⟨word_correctness, erasedCount, erased_fails⟩
  sensitivity := sensitivity turnArena.Law cyclicCount erasedCount erased_fails
  dependence := count_depends

def turnRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_correctness) (Realization turnSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport.turnUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport.turnEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨turnArena⟩
  objectArena := .source ⟨turnArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source turnArena ⟨turnEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize turnSignature
    (fun _ _ word => cyclicRightTurns (wordEdges word)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport
