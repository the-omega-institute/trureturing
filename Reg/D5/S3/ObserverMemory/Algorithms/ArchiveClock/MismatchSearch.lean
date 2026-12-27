import D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the search result and of the scan budget in the
statements on breadth-first search for two costs of one archive. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch

open _root_.D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Computability

noncomputable section

universe u v w

/-! A clock with two states whose single action resets the state and costs `1` in one state. -/

private abbrev One : Type u := ULift.{u} Unit
private abbrev Two : Type u := ULift.{u} Bool

private abbrev step : Two.{u} → One.{v} → Option (PProd Two.{u} One.{w}) :=
  fun _ _ => some ⟨⟨false⟩, ⟨()⟩⟩
private abbrev cost : Two.{u} → One.{v} → Int := fun x _ => if x.down then 1 else 0
private abbrev both : List Two.{u} := [⟨false⟩, ⟨true⟩]
private abbrev actions : List One.{v} := [⟨()⟩]
private abbrev sameState : Two.{u} → Two.{u} → Bool := fun x y => decide (x.down = y.down)
private abbrev sameReading : One.{w} → One.{w} → Bool := fun _ _ => true
private abbrev sameCost : Int → Int → Bool := fun a b => decide (a = b)

private theorem state_sound (x y : Two.{u}) : sameState x y = true ↔ x = y := by
  rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> simp [sameState]

private theorem reading_sound (a b : One.{w}) : sameReading a b = true ↔ a = b :=
  ⟨fun _ => Subsingleton.elim a b, fun _ => rfl⟩

private theorem cost_sound (a b : Int) : sameCost a b = true ↔ a = b := decide_eq_true_iff

private theorem actions_complete (a : One.{v}) : ∃ j, archiveStartAt actions j = some a :=
  ⟨0, rfl⟩

private theorem both_complete (x : Two.{u}) : ∃ j, archiveStartAt both j = some x := by
  rcases x with ⟨_ | _⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private abbrev search (fuel : Nat) : ArchiveSearchResult One.{v} One.{w} :=
  searchArchiveClock sameState.{u} sameReading sameCost step cost actions both fuel

private theorem not_exhausted (fuel : Nat) : search.{u, v, w} fuel ≠ .exhausted := by
  intro h
  have e := exhausted_replays_agree sameState.{u} state_sound sameReading reading_sound sameCost
    cost_sound step cost actions both fuel actions_complete h [⟨⟨()⟩, ⟨()⟩⟩] 0 1 ⟨false⟩ ⟨true⟩ 0 1
    rfl rfl rfl rfl
  exact absurd e (by decide)

private theorem search_zero : search.{u, v, w} 0 = .fuelExhausted := by
  cases h : search.{u, v, w} 0 with
  | exhausted => exact absurd h (not_exhausted 0)
  | mismatch hit =>
    have b := searchArchiveClock_length_bounds sameState.{u} sameReading sameCost step cost actions
      both 0 hit h
    exact absurd (Nat.le_trans b.1 b.2) (Nat.not_succ_le_zero 0)
  | fuelExhausted => rfl

private theorem search_large : search.{u, v, w} 1 ≠ .fuelExhausted :=
  pair_budget_suffices sameState.{u} state_sound sameReading sameCost step cost actions both both 1
    both_complete (Nat.le_refl 1)

namespace Replays

private abbrev Params : Type (max (u + 1) (v + 1) (w + 1)) :=
  Σ State : Type u, Σ Action : Type v, Σ Reading : Type w, Σ _ : State → State → Bool,
    Σ _ : Reading → Reading → Bool, Σ _ : Int → Int → Bool,
    Σ _ : State → Action → Option (PProd State Reading), Σ _ : State → Action → Int,
    Σ _ : List Action, List State

private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun _ => Nat) (fun p => ArchiveSearchResult p.2.1 p.2.2.1)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ p fuel => searchArchiveClock p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 fuel)
    (fun e => nomatch e)

/-- Every search returns a mismatch with the empty archive. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ _ _ => .mismatch ⟨0, 0, []⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (_ : ∀ a b, sameReading a b = true ↔ a = b)
    (sameCost : Int → Int → Bool) (_ : ∀ a b, sameCost a b = true ↔ a = b)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (fuel : Nat)
    (hit : ArchiveMismatch Action Reading)
    (_ : (R.readout () ⟨State, Action, Reading, sameState, sameReading, sameCost, step, cost,
      actions, starts⟩ fuel : ArchiveSearchResult Action Reading) = .mismatch hit),
    archiveMismatchReplays step cost sameReading starts hit ∧
      Nat.le Omega.Nat.one hit.archive.length ∧ Nat.le hit.archive.length fuel

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  exact Nat.not_succ_le_zero 0 (h sameState.{u} sameReading.{w} reading_sound sameCost cost_sound
    step cost actions.{v} both 0 ⟨0, 0, []⟩ rfl).2.1

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  exact ⟨⟨Two, One, One, sameState, sameReading, sameCost, step, cost, actions, both⟩, 1, 0,
    fun h => search_large.{u, v, w} (h.trans search_zero.{u, v, w})⟩

def source : Registration arena.{u, v, w} (type_of% @returned_mismatch_replays.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@returned_mismatch_replays.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@returned_mismatch_replays.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``returned_mismatch_replays "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v, w}
    (fun _ p fuel => searchArchiveClock p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 fuel)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 6, 8, 9, 10, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Replays

namespace Agreement

private abbrev Params : Type (max (u + 1) (v + 1) (w + 1)) :=
  Σ State : Type u, Σ Action : Type v, Σ Reading : Type w, Σ _ : State → State → Bool,
    Σ _ : Reading → Reading → Bool, Σ _ : Int → Int → Bool,
    Σ _ : State → Action → Option (PProd State Reading), Σ _ : State → Action → Int,
    Σ _ : List Action, List State

private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun _ => Nat) (fun p => ArchiveSearchResult p.2.1 p.2.2.1)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ p fuel => searchArchiveClock p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 fuel)
    (fun e => nomatch e)

/-- Every search is reported as exhausted. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ _ _ => .exhausted) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (_ : ∀ x y, sameState x y = true ↔ x = y)
    (sameReading : Reading → Reading → Bool) (_ : ∀ a b, sameReading a b = true ↔ a = b)
    (sameCost : Int → Int → Bool) (_ : ∀ a b, sameCost a b = true ↔ a = b)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (fuel : Nat)
    (_ : ∀ a, ∃ j, archiveStartAt actions j = some a)
    (_ : (R.readout () ⟨State, Action, Reading, sameState, sameReading, sameCost, step, cost,
      actions, starts⟩ fuel : ArchiveSearchResult Action Reading) = .exhausted)
    (archive : List (PProd Action Reading)) (i j : Nat) (x y : State) (left right : Int)
    (_ : archiveStartAt starts i = some x) (_ : archiveStartAt starts j = some y)
    (_ : replayArchiveClock step cost sameReading archive x = some left)
    (_ : replayArchiveClock step cost sameReading archive y = some right), left = right

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  exact absurd (h sameState.{u} state_sound sameReading.{w} reading_sound sameCost cost_sound step
    cost actions.{v} both 0 actions_complete rfl [⟨⟨()⟩, ⟨()⟩⟩] 0 1 ⟨false⟩ ⟨true⟩ 0 1
    rfl rfl rfl rfl) (by decide)

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  exact ⟨⟨Two, One, One, sameState, sameReading, sameCost, step, cost, actions, both⟩, 1, 0,
    fun h => search_large.{u, v, w} (h.trans search_zero.{u, v, w})⟩

def source : Registration arena.{u, v, w} (type_of% @exhausted_replays_agree.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exhausted_replays_agree.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exhausted_replays_agree.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``exhausted_replays_agree "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v, w}
    (fun _ p fuel => searchArchiveClock p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 fuel)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 7, 9, 10, 11, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Agreement

namespace Budget

private abbrev sig : Signature :=
  signature (Type u) (fun State => List State) (fun _ => Nat)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ states => archiveStatePairBudget states.length) (fun e => nomatch e)

/-- Every budget is replaced by `0`. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (_ : ∀ x y, sameState x y = true ↔ x = y)
    (sameReading : Reading → Reading → Bool) (sameCost : Int → Int → Bool)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts states : List State) (fuel : Nat)
    (_ : ∀ x, ∃ j, archiveStartAt states j = some x)
    (_ : Nat.le (R.readout () State states) fuel),
    ¬ searchArchiveClock sameState sameReading sameCost step cost actions starts fuel =
      .fuelExhausted

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  exact h sameState.{u} state_sound sameReading.{w} sameCost step cost actions.{v} both both 0
    both_complete (Nat.le_refl 0) search_zero

def source : Registration arena.{u, v, w} (type_of% @pair_budget_suffices.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pair_budget_suffices.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w}.Law actual rejected rejected_law
  dependence := fun _ => ⟨Two, [], both, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pair_budget_suffices.{u, v, w}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``pair_budget_suffices "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ _ states => archiveStatePairBudget states.length)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Budget

end

end Reg.D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch
