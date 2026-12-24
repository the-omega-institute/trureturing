import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor

namespace Reg.D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor

open _root_.D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Nat × Nat × Nat
  State := fun _ => Nat
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun i p s =>
    read p.1 s (if i then p.2.2 else p.2.1)) (fun e => nomatch e)

def disabled (i : Bool) : Realization signature :=
  realize signature (fun j p s => if j = i then 0 else actual.readout j p s) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {c s t k l : Nat}, s ≠ t →
    R.readout false (c, k, l) s = R.readout false (c, k, l) t →
    R.readout true (c, k, l) s = R.readout true (c, k, l) t → k = l

private theorem disabled_fails (i : Bool) : ¬ arena.Law (disabled i) := by
  intro h
  cases i
  · exact Nat.one_ne_zero (@h 0 0 1 1 0 (by decide) rfl rfl)
  · exact Nat.zero_ne_one (@h 0 0 1 0 1 (by decide) rfl rfl)

def family : Registration arena (type_of% @agreement_unique) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@agreement_unique, disabled false, disabled_fails false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨disabled i, ?_, ?_, disabled_fails i⟩
      · intro j hj
        funext p s
        change actual.readout j p s = if j = i then 0 else actual.readout j p s
        rw [ite_eq_right hj]
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    change Bool at i
    cases i <;> exact ⟨(0, 0, 0), 0, 2, by decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@agreement_unique) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor.agreement_unique.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]
end Reg.D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor
