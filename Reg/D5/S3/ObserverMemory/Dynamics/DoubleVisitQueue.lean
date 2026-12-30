import D5.S3.ObserverMemory.Dynamics.DoubleVisitQueue
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registrations for the two binary FIFO comparison laws. -/

namespace Reg.D5.S3.ObserverMemory.Dynamics.DoubleVisitQueue

open _root_.D5.S3.ObserverMemory.Dynamics.DoubleVisitQueue
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

universe u v
noncomputable section
attribute [local instance] Classical.propDecidable

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig := realize sig (fun _ _ m => m) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

namespace Prefix

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {C : Type u} {I : C → Type v} [∀ c, DecidableEq (I c)] {n : ℕ}
      (schedule : ∀ c, Schedule (I c) n) (init : ∀ c, I c → Bool)
      (j : Fin (n + 1)) (k : ℕ),
      correctCount schedule init j true k ≤ correctCount schedule init j false k ∧
        (correctCount schedule init j true k < correctCount schedule init j false k ↔
          (HasInitialError schedule init j false ∧ 10 ≤ k) ∨
          (HasInitialError schedule init j true ∧ 5 ≤ R.readout () () k))

private def exampleClock : Schedule (ULift.{v} Unit) 1 where
  phase := finTwoEquiv.trans
    { toFun := fun b => (⟨()⟩, b)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟨⟩⟩, _⟩; rfl }
  inOrder := by rintro ⟨⟨⟩⟩; decide

private theorem bad : ¬ arena.{u,v}.Law erased := by
  intro h
  let schedule : ULift.{u} Unit → Schedule (ULift.{v} Unit) 1 := fun _ => exampleClock
  let init : ULift.{u} Unit → ULift.{v} Unit → Bool := fun _ _ => true
  have present : HasInitialError schedule init (1 : Fin 2) true := ⟨⟨()⟩, rfl, rfl⟩
  have hs := (prefix_dominance schedule init 1 5).2.mpr (Or.inr ⟨present, by decide⟩)
  rcases (h schedule init 1 5).2.mp hs with hleft | hright
  · exact (by decide : ¬10 ≤ 5) hleft.2
  · exact (by decide : ¬5 ≤ 0) hright.2

def source : Registration arena.{u,v} (type_of% @prefix_dominance.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prefix_dominance.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.{u,v}.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prefix_dominance.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``prefix_dominance "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.DoubleVisitQueue
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prefix

namespace Window

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {C : Type u} {I : C → Type v} [∀ c, DecidableEq (I c)] {n : ℕ}
      (schedule : ∀ c, Schedule (I c) n) (init : ∀ c, I c → Bool)
      (j : Fin (n + 1)) (start : ℕ),
      let first := HasInitialError schedule init j false
      let second := HasInitialError schedule init j true
      (105 - (correctCount schedule init j true (R.readout () () start + 105) -
          correctCount schedule init j true start) =
        if first ∧ second then 75 else if first ∨ second then 50 else 0) ∧
      (105 - (correctCount schedule init j false (start + 105) -
          correctCount schedule init j false start) =
        (if first then 21 else 0) + (if second then 21 else 0))

private theorem bad : ¬ arena.{u,v}.Law erased := by
  intro h
  let schedule : ULift.{u} Empty → Schedule (ULift.{v} Unit) 0 := fun c => nomatch c.down
  let init : ULift.{u} Empty → ULift.{v} Unit → Bool := fun c => nomatch c.down
  have h' := (h schedule init 0 105).1
  change 105 - (correctCount schedule init 0 true 105 - correctCount schedule init 0 true 105) =
    (if HasInitialError schedule init 0 false ∧ HasInitialError schedule init 0 true then 75
      else if HasInitialError schedule init 0 false ∨ HasInitialError schedule init 0 true
        then 50 else 0) at h'
  have no (b : Bool) : ¬ HasInitialError schedule init 0 b := by rintro ⟨c, _⟩; exact nomatch c.down
  simp [no] at h'

def source : Registration arena.{u,v} (type_of% @period_errors.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@period_errors.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.{u,v}.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@period_errors.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``period_errors "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.DoubleVisitQueue
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Window
end
end Reg.D5.S3.ObserverMemory.Dynamics.DoubleVisitQueue
