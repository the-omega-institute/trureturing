import D5.S3.Combinatorics.Geometry.Permutohedra.RossiGreedyIntervals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The merge-source rank observation on all ordered partitions. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiGreedyIntervals

open _root_.Rossi
open _root_.Rossi.GreedyIntervals
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit


private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (OrderedPartition) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => sourceRank p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (p : OrderedPartition n),
    R.readout () n p = (rank (p.toCuts : Face n)).toNat

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let p : OrderedPartition 1 := ⟨0, fun _ => 0, fun a => ⟨0, by apply Fin.ext; have := a.isLt; omega⟩⟩
  have bad := law p
  rw [p.rank_toCuts] at bad
  change (1 : ℕ) = ((1 : ℤ) - 1).toNat at bad
  omega

noncomputable def evidence : Registration arena (type_of% (@Rossi.GreedyIntervals.sourceRank_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.GreedyIntervals.sourceRank_eq, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    let oneBlock : OrderedPartition 2 :=
      ⟨0, fun _ => 0, fun a => ⟨0, by apply Fin.ext; have := a.isLt; omega⟩⟩
    let twoBlocks : OrderedPartition 2 := ⟨1, id, Function.surjective_id⟩
    exact ⟨2, oneBlock, twoBlocks, by decide⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.GreedyIntervals.sourceRank_eq) (Realization signature) Unit Unit where
  unitName := `Rossi.GreedyIntervals.sourceRank_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiGreedyIntervals.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => sourceRank p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiGreedyIntervals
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

end Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiGreedyIntervals
