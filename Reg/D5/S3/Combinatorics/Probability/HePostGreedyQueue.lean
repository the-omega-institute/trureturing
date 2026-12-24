import D5.S3.Combinatorics.Probability.HePostGreedyQueue
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for finite queue updates and the empty-return count. -/

namespace Reg.D5.S3.Combinatorics.Probability.HePostGreedyQueue

open _root_.D5.S3.Combinatorics.Probability.HePostGreedyQueue
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

namespace EmptyCount

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature := realize signature
  (fun _ _ t => (2 * t).choose t) (fun e => nomatch e)

private def rejected : Realization signature := realize signature
  (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ t : ℕ, Nat.card (Ending (2 * t) []) = R.readout () () t

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law 0
  change Nat.card (Ending (2 * 0) []) = 0 at h
  rw [card_ending_empty] at h
  exact (by decide : (2 * 0).choose 0 ≠ 0) h

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨(), 0, 1, by decide⟩

def evidence : Registration arena (type_of% @card_ending_empty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_ending_empty, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_ending_empty) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.card_ending_empty.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostGreedyQueue.EmptyCount.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.HePostGreedyQueue
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EmptyCount

namespace ReadEmptyInput

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => List Bool) (fun _ => List Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ queue => run queue []) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ queue : List Bool, R.readout () () queue = queue

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  cases law [true]

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨(), [], [true], by decide⟩

def evidence : Registration arena (type_of% @run_nil) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨run_nil, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_nil) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.run_nil.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostGreedyQueue.ReadEmptyInput.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.HePostGreedyQueue
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReadEmptyInput

namespace ReadNonemptyInput

private abbrev signature : Signature := SingleDependentReadout.signature (Σ _ : List Bool, Bool)
  (fun _ => List Bool) (fun _ => List Bool)

private def actual : Realization signature := realize signature
  (fun _ p input => run p.1 (p.2 :: input)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (queue : List Bool) (bit : Bool) (input : List Bool),
    R.readout () ⟨queue, bit⟩ input = run (step queue bit) input

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  cases law [] false []

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨⟨[], false⟩, [], [false], by decide⟩

def evidence : Registration arena (type_of% @run_cons) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨run_cons, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_cons) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.run_cons.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostGreedyQueue.ReadNonemptyInput.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.HePostGreedyQueue
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReadNonemptyInput

namespace ReadConcatenatedInput

private abbrev signature : Signature := SingleDependentReadout.signature
  (Σ _ : List Bool, List Bool) (fun _ => List Bool) (fun _ => List Bool)

private def actual : Realization signature := realize signature
  (fun _ p second => run p.1 (p.2 ++ second)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (queue first second : List Bool),
    R.readout () ⟨queue, first⟩ second = run (run queue first) second

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  cases law [true] [] []

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨⟨[], []⟩, [], [true], by decide⟩

def evidence : Registration arena (type_of% @run_append) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨run_append, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_append) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.run_append.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostGreedyQueue.ReadConcatenatedInput.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.HePostGreedyQueue
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReadConcatenatedInput

end
end Reg.D5.S3.Combinatorics.Probability.HePostGreedyQueue
