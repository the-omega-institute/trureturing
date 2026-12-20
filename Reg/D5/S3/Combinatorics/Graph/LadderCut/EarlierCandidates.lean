import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.LadderCut.EarlierCandidates
import Reg.Support.UniverseSingleReadout

/-! The occupancy loss readout distinguishes deletions that preserve a column
from those that empty it in the comparison with the incident boundary loss. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.EarlierCandidates

open LeanInformationAudit
open _root_.BipartiteLadder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private abbrev Parameters := Σ n : ℕ, Σ _ : Finset (Vertex n), Vertex n

private abbrev LossSignature :=
  signature Parameters (fun p => Finset (Vertex p.1) → Vertex p.1 → ℕ) (fun _ => ℕ)

private def actual : Realization LossSignature :=
  realize LossSignature (fun _ p loss => loss p.2.1 p.2.2) (fun e => nomatch e)

private def constantTwo : Realization LossSignature :=
  realize LossSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := LossSignature
  Law R := ∀ {n : ℕ} [NeZero n] (t : Bool) (hn : 3 ≤ n)
    (d : Finset (Vertex n)) (w : Vertex n), w ∉ d →
      (R.readout () ⟨n, d, w⟩ (@occupancyLoss n) <
        (lostBoundaries t (by omega) d w).card ↔ earlierCandidate t hn d w)

private theorem constantTwo_rejected : ¬ arena.Law constantTwo := by
  intro h
  let hn : 3 ≤ (3 : ℕ) := by decide
  let d : Finset (Vertex 3) := {(1, true)}
  let w : Vertex 3 := (0, false)
  have hw : w ∉ d := by decide
  have hit : earlierCandidate false hn d w :=
    Or.inr ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩
  have hbound : ¬ 2 < (lostBoundaries false (by decide : 2 ≤ (3 : ℕ)) d w).card := by
    decide
  exact hbound ((h false hn d w hw).mpr hit)

private theorem actual_varies : ObservationalDependence LossSignature actual := by
  rintro ⟨⟩
  refine ⟨⟨3, {(1, true)}, (0, false)⟩, @occupancyLoss 3, (fun _ _ => 2), ?_⟩
  decide

def lossEvidence : Registration arena (type_of% @earlier_candidate_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@earlier_candidate_iff, constantTwo, constantTwo_rejected⟩
  sensitivity := sensitivity arena.Law actual constantTwo constantTwo_rejected
  dependence := actual_varies

def lossRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@earlier_candidate_iff) (Realization LossSignature) Unit Unit where
  unitName := `BipartiteLadder.earlier_candidate_iff.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.EarlierCandidates.lossEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨lossEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize LossSignature (fun _ p loss => loss p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.EarlierCandidates
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.EarlierCandidates
