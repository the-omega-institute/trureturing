import D5.S3.Combinatorics.Permutation.StrictPermutationMajority
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Permutation.StrictPermutationMajority

open _root_.D5.S3.Combinatorics.Permutation.StrictPermutationMajority
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual := realize sig (fun _ _ t => t) (fun e => nomatch e)
private def erased := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} [Fintype I] [DecidableEq I]
    (P : Finset (Equiv.Perm I)) (t : ℕ) (_ : ∀ i, ∃ j, P.card / 2 + 1 ≤ votes P i j),
    (∃! q : Equiv.Perm I, ∀ i, P.card / 2 + 1 ≤ votes P i (q i)) ∧
      Fintype.card I * (P.card / 2 + 1) ≤
        P.card * R.readout () () t + ∑ d ∈ Finset.range (Fintype.card I + 1),
          (Fintype.card I).choose d * numDerangements d * (Fintype.card I - d - t)

private theorem bad : ¬ arena.{u}.Law erased := by
  intro h
  let I := ULift.{u} Unit
  let P : Finset (Equiv.Perm I) := {Equiv.refl I}
  have hm (i : I) : ∃ j, P.card / 2 + 1 ≤ votes P i j :=
    ⟨i, by simp [P, votes, Finset.filter_singleton]⟩
  have hb := (h P 1 hm).2
  have hc : Fintype.card I = 1 := by simp [I]
  rw [hc] at hb
  simp [P, erased] at hb
  exact (show ¬ 1 ≤ 0 by decide) hb

def source : Registration arena.{u} (type_of% @strict_majority_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@strict_majority_bound.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@strict_majority_bound.{u}) (Realization sig) Unit Unit where
  unitName := .str ``strict_majority_bound "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.StrictPermutationMajority
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.StrictPermutationMajority
