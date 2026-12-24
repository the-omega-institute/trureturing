import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.BoundedDegree.LadderRankCount
import Reg.Support.SingleDependentReadout

/-! Rank observations of a ladder with prescribed end rows. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BoundedDegree.LadderRankCount

open Parking.Ladder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.SingleDependentReadout

noncomputable section

abbrev Parameters := Σ _m : ℕ, Σ _left : Option Bool, Option Bool

abbrev stage := signature Parameters (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization stage :=
  realize stage (fun _ p k => jammedRankCount (columns p.1 p.2.1 p.2.2) k) (fun e => nomatch e)

private def zero : Realization stage :=
  realize stage (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := stage
  Law R := ∀ (m : ℕ) (left right : Option Bool) (k : ℕ),
    R.readout () ⟨m, left, right⟩ k = rankFormula m left right k

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  have h' := h 0 (some true) (some true) 1
  exact (by decide +kernel : (0 : ℕ) ≠ rankFormula 0 (some true) (some true) 1) h'

def evidence : Registration arena (type_of% @jammedRankCount_columns) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨jammedRankCount_columns, zero, zero_rejected⟩
  sensitivity := sensitivity arena.Law actual zero zero_rejected
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨0, some true, some true⟩, 1, 2, ?_⟩
    change jammedRankCount (columns 0 (some true) (some true)) 1 ≠
      jammedRankCount (columns 0 (some true) (some true)) 2
    rw [jammedRankCount_columns, jammedRankCount_columns]
    decide +kernel

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@jammedRankCount_columns) (Realization stage) Unit Unit where
  unitName := `Parking.Ladder.jammedRankCount_columns.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.BoundedDegree.LadderRankCount.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize stage (fun _ p k => jammedRankCount (columns p.1 p.2.1 p.2.2) k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.LadderRankCount
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.BoundedDegree.LadderRankCount
