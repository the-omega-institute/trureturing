import D5.S3.Arith.Digits.HarshadBaseTwentyFour
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.Digits.HarshadBaseTwentyFour

open LeanInformationAudit
open _root_.D5.S3.Arith.Digits.HarshadBaseTwentyFour
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

abbrev signature : Signature where
  Params := Nat → Nat
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ a k => a (k + 1)) (fun e => nomatch e)

noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

/-- Observe the child in the termination clause of the full theorem. -/
abbrev arena : Arena where
  signature := signature
  Law R :=
    ReachableDepth 27 ∧
      (∀ k : Nat, ReachableDepth k → k ≤ 27) ∧
      ¬ (∃ a : Nat → Nat, a 0 = 1 ∧ ∀ k : Nat, QuotientStep (a k) (R.readout () a k))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  apply h.2.2
  refine ⟨fun _ => 1, rfl, ?_⟩
  intro k
  change QuotientStep 1 2
  have hsum : digitSum 2 = 2 := by
    unfold digitSum
    rw [Nat.digits_of_lt 24 2 (by decide) (by decide)] <;> rfl
  unfold QuotientStep
  rw [hsum]
  exact ⟨⟨1, rfl⟩, by decide, by decide⟩

noncomputable def sourceRegistration : Registration arena (type_of% result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (@Subsingleton.elim Unit _ j i)).elim,
        rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(id : Nat → Nat), 0, 1, ?_⟩
    change (1 : Nat) ≠ 2
    decide

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Digits.HarshadBaseTwentyFour.result.__information_unit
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
  readout := some (realize signature (fun _ a k => a (k + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Digits.HarshadBaseTwentyFour
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "body", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Digits.HarshadBaseTwentyFour
