import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.RegularMatchings

set_option autoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

namespace Reg.GuoWu52.RegularMatchings

open Finset
open _root_.Matrix.RegularPadding

noncomputable section

namespace Matchings

-- The source theorem has two independently quantified rigid universes.
set_option linter.checkUnivs false in
private abbrev signature.{u, v} : Signature where
  Params := Σ _ : Type u, Type v
  State := fun p => Finset (p.1 × p.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

set_option linter.checkUnivs false in
private abbrev arena.{u, v} : Arena where
  signature := signature.{u, v}
  Law readout := ∀ {R : Type u} {C : Type v} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
      (M : Matrix R C ℤ) (d k : ℕ),
    k ≤ Fintype.card R → k ≤ Fintype.card C →
    (∀ i j, 0 ≤ M i j) → (∀ i, ∑ j, M i j ≤ (d : ℤ)) →
    (∀ j, ∑ i, M i j ≤ (d : ℤ)) → (∑ i, ∑ j, M i j) = (d : ℤ) * k →
    ∃ E : Fin d → Finset (R × C),
      (∀ a, readout.readout () ⟨R, C⟩ (E a) = k) ∧
      (∀ a, Set.InjOn Prod.fst (↑(E a) : Set (R × C)) ∧
        Set.InjOn Prod.snd (↑(E a) : Set (R × C))) ∧
      (∀ i j, M i j = ((univ.filter fun a => (i, j) ∈ E a).card : ℤ)) ∧
      (∀ i, (∑ j, M i j) = (d : ℤ) → ∀ a, ∃ j, (i, j) ∈ E a)

private def actual.{u, v} : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ _ edges => edges.card) (fun a => nomatch a)

private def rejected.{u, v} : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ _ _ => 1) (fun a => nomatch a)

private theorem rejects.{u, v} : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro h
  let M : Matrix (ULift.{u} Unit) (ULift.{v} Unit) ℤ := 0
  obtain ⟨_, card, _⟩ := h M 1 0 (Nat.zero_le _) (Nat.zero_le _)
    (by intro i j; simp [M]) (by intro i; simp [M]) (by intro j; simp [M]) (by simp [M])
  exact (by decide : ¬ 1 = 0) (card 0)

def evidence.{u, v} : Registration arena.{u, v} (type_of% @Matrix.RegularPadding.exists_projected_matchings.{u, v}) where
  actual := actual.{u, v}
  bridge := Iff.rfl
  variation := ⟨@Matrix.RegularPadding.exists_projected_matchings.{u, v}, rejected.{u, v}, rejects.{u, v}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected.{u, v}, ?_, rfl, rejects.{u, v}⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    exact ⟨⟨ULift.{u} Unit, ULift.{v} Unit⟩, ∅, {(⟨()⟩, ⟨()⟩)}, by simp [actual, realize]⟩

def registration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Matrix.RegularPadding.exists_projected_matchings.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := Lean.Name.str ``Matrix.RegularPadding.exists_projected_matchings "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v} (fun _ _ edges => edges.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.RegularMatchings
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Matchings

end

end Reg.GuoWu52.RegularMatchings
