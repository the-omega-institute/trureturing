import D5.S3.Arith.Additive.WesleyFibonacciFourColoring
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.Additive.WesleyFibonacciFourColoring

open _root_.D5.S3.Arith.Additive.FibonacciSuperAccessibility (fibSet HasDiffSeq)
open _root_.D5.S3.Arith.Additive.WesleyFibonacciFourColoring (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature : Signature where
  Params := ℕ → ℕ
  State _ := ℕ
  Role := Fin 3
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ c n => c n) (fun e => nomatch e)

private def rejected (i : Fin 3) : Realization signature :=
  realize signature (fun j c n => if j = i then ![0, 5, 1] i else c n) (fun e => nomatch e)

private def lowerRole : Fin 3 := ⟨0, by decide⟩
private def upperRole : Fin 3 := ⟨1, by decide⟩
private def avoidanceRole : Fin 3 := ⟨2, by decide⟩

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∃ c : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ R.readout lowerRole c n ∧ R.readout upperRole c n ≤ 4) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ¬ HasDiffSeq fibSet {n : ℕ | R.readout avoidanceRole c n = j} 3

private theorem first_three {A : Set ℕ} (h : ∀ n ∈ Set.Icc (1 : ℕ) 3, n ∈ A) :
    HasDiffSeq fibSet A 3 := by
  refine ⟨fun i => i + 1, le_rfl, ?_, ?_⟩
  · intro i _
    change i + 1 < (i + 1) + 1 ∧ (i + 1 + 1) - (i + 1) ∈ fibSet
    refine ⟨by omega, ?_⟩
    have hd : (i + 1 + 1) - (i + 1) = 1 := by omega
    rw [hd]
    exact ⟨1, le_rfl, rfl⟩
  · intro i hi
    apply h (i + 1)
    change 1 ≤ i + 1 ∧ i + 1 ≤ 3
    omega

private theorem rejected_law (i : Fin 3) : ¬ arena.Law (rejected i) := by
  rintro ⟨c, range, avoids⟩
  have hconstant (n : ℕ) : (rejected i).readout i c n = ![0, 5, 1] i := ite_eq_left rfl
  fin_cases i
  · have hbad := (range 1).1
    change 1 ≤ (rejected lowerRole).readout lowerRole c 1 at hbad
    have hz : (rejected lowerRole).readout lowerRole c 1 = 0 := hconstant 1
    exact (by decide : ¬ (1 ≤ 0)) (hz ▸ hbad)
  · have hbad := (range 1).2
    change (rejected upperRole).readout upperRole c 1 ≤ 4 at hbad
    have hz : (rejected upperRole).readout upperRole c 1 = 5 := hconstant 1
    exact (by decide : ¬ (5 ≤ 4)) (hz ▸ hbad)
  · apply avoids 1 le_rfl (by decide)
    exact first_three (fun n _ => hconstant n)

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected lowerRole, rejected_law lowerRole⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_law i⟩
      intro j hji
      funext c n
      exact (ite_eq_right hji).symm
    · intro e
      exact nomatch e
  dependence := by
    intro i
    obtain ⟨c, range, avoids⟩ := result
    have hdifferent : ∃ n ∈ Set.Icc (1 : ℕ) 3, c n ≠ c 1 := by
      classical
      by_contra h
      apply avoids (c 1) (range 1).1 (range 1).2
      refine first_three fun n hn => ?_
      change c n = c 1
      by_contra hne
      exact h ⟨n, hn, hne⟩
    obtain ⟨n, _, hn⟩ := hdifferent
    exact ⟨c, n, 1, hn⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c n => c n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.WesleyFibonacciFourColoring
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- The function operand of c n in 1 ≤ c n.
      path := #["arg", "body", "fn", "arg", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }, {
      -- The function operand of c n in c n ≤ 4.
      path := #["arg", "body", "fn", "arg", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }, {
      -- The function operand of c n in the global color class.
      path := #["arg", "body", "arg", "body", "body", "body", "arg",
        "fn", "arg", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.WesleyFibonacciFourColoring
