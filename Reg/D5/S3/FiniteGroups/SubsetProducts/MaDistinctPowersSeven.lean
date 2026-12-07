import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven
import Mathlib.Algebra.Group.PUnit
import Reg.Support.DependentFamily

/-! The input set's cardinality controls whether the set can be enumerated by seven indices. -/

namespace Reg.D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven

open _root_.D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

abbrev signature : Signature where
  Params := Type
  State G := Finset G
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ A => A.card) (fun e => nomatch e)

private def constantSeven : Realization signature :=
  realize signature (fun _ _ _ => 7) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (G : Type) [Group G] [Finite G] (A : Finset G),
    R.readout () G A = 7 →
    (∀ (x : G) (k : ℕ), 2 ≤ k → k ≤ 8 → orderOf x ≠ k) →
    ∃ a : Fin 7 ≃ {x : G // x ∈ A},
      Function.Injective (fun i : Fin 7 => (a i : G) ^ (i.val + 1))

private theorem constant_seven_fails : ¬ arena.Law constantSeven := by
  intro h
  have horders (x : PUnit) (k : ℕ) (hk : 2 ≤ k) (_ : k ≤ 8) : orderOf x ≠ k := by
    rw [show x = 1 from Subsingleton.elim _ _, orderOf_one]
    omega
  obtain ⟨a, _⟩ := h PUnit ∅ rfl horders
  exact Finset.notMem_empty _ (a 0).property

def sourceRegistration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, constantSeven, constant_seven_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨constantSeven, ?_, rfl, constant_seven_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨PUnit, ∅, {1}, ?_⟩
    change (∅ : Finset PUnit).card ≠ ({1} : Finset PUnit).card
    simp

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven.cardinality
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven
