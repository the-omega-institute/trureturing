import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

/-! Occupancy loss observes a vertex at a fixed deletion set. The count bridge
observes a seam-specific start-count function at a fixed deletion set. -/

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate

open LeanInformationAudit
open _root_.BipartiteLadder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private def sizeTwo : 2 ≤ (2 : ℕ) := by decide

private def singletonDeletions : Finset (Vertex 2) := {(0, true), (1, false), (1, true)}

private def lastVertex : Vertex 2 := (0, false)

private abbrev DeletionParameters := Σ n : ℕ, Finset (Vertex n)

private abbrev LossSignature := signature DeletionParameters (fun p => Vertex p.1) (fun _ => ℕ)

private def losses : Realization LossSignature :=
  realize LossSignature (fun _ p v => occupancyLoss p.2 v) (fun e => nomatch e)

private def zeroLosses : Realization LossSignature :=
  realize LossSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev lossArena : Arena where
  signature := LossSignature
  Law R := ∀ {n : ℕ} [NeZero n] (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : Vertex n), v ∉ d →
    Nat.card (ColumnStart twisted hn (insert v d)) + R.readout () ⟨n, d⟩ v =
      Nat.card (ColumnStart twisted hn d) + (lostBoundaries twisted hn d v).card

private theorem zeroLosses_rejected : ¬ lossArena.Law zeroLosses := by
  intro h
  have survives : lastVertex ∉ singletonDeletions := by decide
  have actual := columnStart_insert false sizeTwo singletonDeletions lastVertex survives
  have zero := h false sizeTwo singletonDeletions lastVertex survives
  have loss : occupancyLoss singletonDeletions lastVertex = 1 := by decide
  change Nat.card (ColumnStart false sizeTwo (insert lastVertex singletonDeletions)) + 0 =
    Nat.card (ColumnStart false sizeTwo singletonDeletions) +
      (lostBoundaries false sizeTwo singletonDeletions lastVertex).card at zero
  rw [loss] at actual
  omega

private theorem losses_vary : ObservationalDependence LossSignature losses := by
  rintro ⟨⟩
  exact ⟨⟨2, {(1, true)}⟩, (0, false), (1, false), by decide⟩

def lossEvidence : Registration lossArena (type_of% @columnStart_insert) where
  actual := losses
  bridge := Iff.rfl
  variation := ⟨@columnStart_insert, zeroLosses, zeroLosses_rejected⟩
  sensitivity := sensitivity lossArena.Law losses zeroLosses zeroLosses_rejected
  dependence := losses_vary

def lossRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@columnStart_insert) (Realization LossSignature) Unit Unit where
  unitName := `BipartiteLadder.columnStart_insert.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate.lossEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨lossArena⟩
  objectArena := .source ⟨lossArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lossArena ⟨lossEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LossSignature (fun _ p v => occupancyLoss p.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev CountSignature :=
  signature DeletionParameters (fun p => Finset (Vertex p.1) → ℕ) (fun _ => ℕ)

private def counts : Realization CountSignature :=
  realize CountSignature (fun _ p count => count p.2) (fun e => nomatch e)

private def zeroCounts : Realization CountSignature :=
  realize CountSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev countArena : Arena where
  signature := CountSignature
  Law R := ∀ {n : ℕ} [NeZero n] (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)),
    Nat.card (ColumnStart twisted hn d) = R.readout () ⟨n, d⟩ (startCount twisted hn)

private theorem zeroCounts_rejected : ¬ countArena.Law zeroCounts := by
  intro h
  have zero : Nat.card (ColumnStart false sizeTwo singletonDeletions) = 0 :=
    h false sizeTwo singletonDeletions
  rw [natCard_columnStart] at zero
  have one : startCount false sizeTwo singletonDeletions = 1 := by decide
  omega

private theorem counts_vary : ObservationalDependence CountSignature counts := by
  rintro ⟨⟩
  let h : 2 ≤ (3 : ℕ) := by decide
  refine ⟨⟨3, {(0, true), (1, true), (2, true)}⟩, startCount false h, startCount true h, ?_⟩
  decide

def countEvidence : Registration countArena (type_of% @natCard_columnStart) where
  actual := counts
  bridge := Iff.rfl
  variation := ⟨@natCard_columnStart, zeroCounts, zeroCounts_rejected⟩
  sensitivity := sensitivity countArena.Law counts zeroCounts zeroCounts_rejected
  dependence := counts_vary

def countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@natCard_columnStart) (Realization CountSignature) Unit Unit where
  unitName := `BipartiteLadder.natCard_columnStart.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate.countEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CountSignature (fun _ p count => count p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.ColumnStartUpdate
