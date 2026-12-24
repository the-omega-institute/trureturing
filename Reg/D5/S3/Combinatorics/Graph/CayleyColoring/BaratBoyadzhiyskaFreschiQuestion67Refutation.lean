import D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Cardinality observation for the selected surplus layer in the Cayley family. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation

open _root_.D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

abbrev signature : Signature where
  Params := ℕ
  State m := Finset (H m)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ T => T.card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ,
    ∃ (m : ℕ) (T : Finset (H m)), 0 ∉ T ∧ R.readout () m T = k ∧
      0 ∉ generators T ∧ (∀ g ∈ generators T, -g ∈ generators T) ∧
      (addCayley (generators T : Set (A m))).Connected ∧
      (∀ v : A m, (((addCayley (generators T : Set (A m))).neighborSet v).ncard : ℝ) =
        (Fintype.card (A m) : ℝ) / 2 + k) ∧
      (0 : A m) ≠ (2, 0) ∧
      ¬ (addCayley (generators T : Set (A m))).Adj 0 (2, 0) ∧
      ∀ (c : A m → A m → Fin 2),
        (∀ g ∈ generators T, ∀ x y, c x (x + g) = c y (y + g)) →
        ∀ u, (addCayley (generators T : Set (A m))).Adj 0 u →
          (addCayley (generators T : Set (A m))).Adj u (2, 0) →
          c 0 u = c u (2, 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, hzero, _⟩ := h 1
  exact Nat.zero_ne_one hzero

def family : Registration arena (type_of% @exact_surplus) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_surplus, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨0, ∅, {0}, ?_⟩
    change (∅ : Finset (H 0)).card ≠ ({0} : Finset (H 0)).card
    simp

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@exact_surplus) (Realization signature) ℕ Unit where
  unitName := `D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation.exact_surplus.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => T.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation
