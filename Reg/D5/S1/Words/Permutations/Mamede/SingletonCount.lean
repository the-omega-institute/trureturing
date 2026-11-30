import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Words.Permutations.Mamede.SingletonCount
import Reg.Support.DependentFamily

/-! Source-bound observations and whole-family interventions. -/

open LeanInformationAudit
open _root_.D5.S1.Words.Permutations.MamedeAdjacentWords
open _root_.D5.S1.Words.Permutations.Mamede.CommutationClasses
open _root_.D5.S1.Words.Permutations.Mamede.SingletonCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S1.Words.Permutations.Mamede.SingletonCount
noncomputable section

private theorem identity_count :
    Nat.card (SingletonClasses 3 (1 : Equiv.Perm (Fin 4))) = 1 := by
  rw [← Nat.card_congr (singletonClassEquiv 3 1), Nat.card_eq_one_iff_exists]
  refine ⟨⟨[], ⟨by simp [validWord], by simp⟩, trivial, by simp [wordProduct]⟩, ?_⟩
  intro a
  apply Subtype.ext
  have h := a.property.1.2 [] (by simp [validWord])
    ((show wordProduct 3 [] = 1 by simp [wordProduct]).trans a.property.2.2.symm)
  exact List.eq_nil_of_length_eq_zero (by simpa using h)

private theorem distant_pair_count :
    Nat.card (SingletonClasses 3 (wordProduct 3 [1, 3])) = 0 := by
  rw [← Nat.card_congr (singletonClassEquiv 3 _), Nat.card_eq_zero]
  left
  constructor
  rintro ⟨w, hw⟩
  have hlen := hw.1.2 [1, 3] (by simp [validWord]) hw.2.2.symm
  simp only [List.length_cons, List.length_nil] at hlen
  rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, t⟩⟩⟩
  · have h := hw.2.2
    revert h
    decide
  · obtain ⟨hi, hin⟩ := hw.1.1 i (by simp)
    have h := hw.2.2
    interval_cases i <;> revert h <;> decide
  · obtain ⟨hi, hin⟩ := hw.1.1 i (by simp)
    obtain ⟨hj, hjn⟩ := hw.1.1 j (by simp)
    have h := hw.2.2
    have hc := hw.2.1.1
    interval_cases i <;> interval_cases j <;> first | (revert h; decide) | omega
  · simp at hlen

abbrev signature : Signature where
  Params := Nat
  State n := Equiv.Perm (Fin (n + 1))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ n σ => Nat.card (SingletonClasses n σ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : Nat), 1 ≤ n → ∀ σ : Equiv.Perm (Fin (n + 1)),
    R.readout () n σ ∈ ({0, 1, 2, 4} : Finset Nat)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 1 (by decide) 1
  change 3 ∈ ({0, 1, 2, 4} : Finset Nat) at he
  revert he
  decide

def family : Registration arena (type_of% (@singleton_commutation_class_count)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨singleton_commutation_class_count, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨3, 1, wordProduct 3 [1, 3], ?_⟩
    change Nat.card (SingletonClasses 3 (1 : Equiv.Perm (Fin 4))) ≠
      Nat.card (SingletonClasses 3 (wordProduct 3 [1, 3]))
    simp [identity_count, distant_pair_count]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@singleton_commutation_class_count) (Realization signature) Type Unit where
  unitName := Lean.Name.str
    `D5.S1.Words.Permutations.Mamede.SingletonCount.singleton_commutation_class_count
    "__information_unit"
  realizationName := `Reg.D5.S1.Words.Permutations.Mamede.SingletonCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n σ => Nat.card (SingletonClasses n σ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Permutations.Mamede.SingletonCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Words.Permutations.Mamede.SingletonCount
