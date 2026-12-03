import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.Maximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! A source-bound audit of the two `B` factors in the twenty-two- and twenty-three-shift ordered-triple counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.Maximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaTwentyTwo : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 22 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (22 * (t - t % 27) + (t % 27) ^ 2 -
        5 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)))

theorem emptyB_fails_twentytwo : ¬ arenaTwentyTwo.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyTwentyTwo : Registration arenaTwentyTwo (type_of% (@result_twentytwo)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_twentytwo, emptyB, emptyB_fails_twentytwo⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaTwentyTwo.Law actual emptyB
    emptyB_fails_twentytwo
  dependence := dependence

def auditTwentyTwo : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_twentytwo) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_twentytwo.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.Maximum.familyTwentyTwo
  realizationSource := none
  generated := false
  arena := .source ⟨arenaTwentyTwo⟩
  objectArena := .source ⟨arenaTwentyTwo⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaTwentyTwo ⟨familyTwentyTwo⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaTwentyThree : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 23 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (23 * (t - t % 27) + (t % 27) ^ 2 -
        4 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)))

theorem emptyB_fails_twentythree : ¬ arenaTwentyThree.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyTwentyThree : Registration arenaTwentyThree (type_of% (@result_twentythree)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_twentythree, emptyB, emptyB_fails_twentythree⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaTwentyThree.Law actual emptyB
    emptyB_fails_twentythree
  dependence := dependence

def auditTwentyThree : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_twentythree) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_twentythree.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.Maximum.familyTwentyThree
  realizationSource := none
  generated := false
  arena := .source ⟨arenaTwentyThree⟩
  objectArena := .source ⟨arenaTwentyThree⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaTwentyThree ⟨familyTwentyThree⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.Maximum
