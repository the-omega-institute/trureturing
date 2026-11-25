import Mathlib.Algebra.Group.ULift
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinWidthFourTransfer

set_option autoImplicit false

/-! The width-four power action and continuation recurrence have separate source readouts. -/

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinWidthFourTransfer

open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinWidthFourTransfer
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinSourceContinuations (sourceClass)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (continuation)

private def alternating : Word 3 := ⟨![0, 1, 0, 1], by decide⟩
private def returning : Word 3 := ⟨![0, 1, 2, 0], by decide⟩

namespace PowerAction

abbrev signature : DependentFamily.Signature where
  Params := (Fin 4 → Int) × Nat
  State := fun _ => Word 3
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Int
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ k p => ((wordTransfer true 3)^k.2).mulVec
      (fun q => k.1 (sourceClass (true, true) q.val)) p)
    (fun e => nomatch e)

def erased : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (v : Fin 4 → Int) (m : Nat) (p : Word 3),
    R.readout () (v, m) p = (quotient ^ m).mulVec v (sourceClass (true, true) p.val)

abbrev sourceScope := type_of% (@power_action)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have h := bad (1 : Fin 4 → Int) 0 alternating
  change (0 : Int) = (quotient ^ 0).mulVec (1 : Fin 4 → Int)
    (sourceClass (true, true) alternating.val) at h
  simp at h

theorem state_dependence :
    actual.readout () ((1 : Fin 4 → Int), 1) alternating ≠
      actual.readout () ((1 : Fin 4 → Int), 1) returning := by
  change ((wordTransfer true 3)^1).mulVec
      (fun q => (1 : Fin 4 → Int) (sourceClass (true, true) q.val)) alternating ≠
    ((wordTransfer true 3)^1).mulVec
      (fun q => (1 : Fin 4 → Int) (sourceClass (true, true) q.val)) returning
  rw [power_action, power_action]
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp power_action, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j distinct
      exact (distinct (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    exact ⟨((1 : Fin 4 → Int), 1), alternating, returning, state_dependence⟩

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@power_action) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinWidthFourTransfer.power_action.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinWidthFourTransfer.PowerAction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ k p => ((wordTransfer true 3)^k.2).mulVec
      (fun q => k.1 (sourceClass (true, true) q.val)) p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinWidthFourTransfer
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

end PowerAction

namespace ContinuationRecurrence

abbrev signature : DependentFamily.Signature where
  Params := Nat
  State := fun _ => Word 3
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Int
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ m p => (continuation true (m + 3) p.val : Int))
    (fun e => nomatch e)

def erased : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (m : Nat) (p : Word 3),
    R.readout () m p =
      ∑ j : Fin 3, (![8, -11, 4] : Fin 3 → Int) j *
        (continuation true (m + 3 - (j.val + 1)) p.val : Int)

abbrev sourceScope := type_of% (@continuation_recurrence)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

private theorem continuation_value (p : Word 3) :
    (continuation true 3 p.val : Int) =
      (quotient ^ 3).mulVec (1 : Fin 4 → Int) (sourceClass (true, true) p.val) :=
  (word_power true 3 3 p).symm.trans (power_action (1 : Fin 4 → Int) 3 p)

theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have h := bad 0 alternating
  have actualZero := (continuation_recurrence 0 alternating).trans h.symm
  rw [continuation_value] at actualZero
  exact (by decide +kernel : (quotient ^ 3).mulVec (1 : Fin 4 → Int)
    (sourceClass (true, true) alternating.val) ≠ 0) actualZero

theorem state_dependence :
    actual.readout () 0 alternating ≠ actual.readout () 0 returning := by
  change (continuation true 3 alternating.val : Int) ≠ (continuation true 3 returning.val : Int)
  rw [continuation_value, continuation_value]
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp continuation_recurrence, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    (P := Nat) (X := fun _ => Word 3) (Y := fun _ => Int) arena.Law actual erased erased_fails
  dependence := fun () => ⟨(0 : Nat), alternating, returning, state_dependence⟩

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@continuation_recurrence) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinWidthFourTransfer.continuation_recurrence.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinWidthFourTransfer.ContinuationRecurrence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ m p => (continuation true (m + 3) p.val : Int)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinWidthFourTransfer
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

end ContinuationRecurrence
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinWidthFourTransfer
