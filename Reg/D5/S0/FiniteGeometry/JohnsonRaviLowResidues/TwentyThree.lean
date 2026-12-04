import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThree
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! Johnson–Ravi's ordered-triple maxima with their original source telescopes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThree

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaNaturalTwentyThree : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 27 ≤ s → s ≤ 81 → s ≤ 3 ^ n → t ≤ 3 ^ n →
      min (t % 81) (81 - t % 81) = 23 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 23 * (s - 23))

private theorem emptyB_fails_NaturalTwentyThree : ¬ arenaNaturalTwentyThree.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 28) (t := 23)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 529 at hcount
  simp at hcount

def familyNaturalTwentyThree : Registration arenaNaturalTwentyThree (type_of% (@greatest_ordered_triple_count_twenty_three)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count_twenty_three, emptyB, emptyB_fails_NaturalTwentyThree⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalTwentyThree.Law actual emptyB
    emptyB_fails_NaturalTwentyThree
  dependence := dependence

def auditNaturalTwentyThree : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count_twenty_three) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count_twenty_three.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThree.familyNaturalTwentyThree
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalTwentyThree⟩
  objectArena := .source ⟨arenaNaturalTwentyThree⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalTwentyThree ⟨familyNaturalTwentyThree⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaPublishedTwentyThree : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 27 ≤ s → s ≤ 81 → s ≤ 3 ^ n → t ≤ 3 ^ n →
      min (t % 81) (81 - t % 81) = 23 →
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedTwentyThree : ¬ arenaPublishedTwentyThree.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 28) (t := 23)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 529 at hcount
  simp at hcount

def familyPublishedTwentyThree : Registration arenaPublishedTwentyThree (type_of% (@problem_7_1_twenty_three)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_twenty_three, emptyB, emptyB_fails_PublishedTwentyThree⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedTwentyThree.Law actual emptyB
    emptyB_fails_PublishedTwentyThree
  dependence := dependence

def auditPublishedTwentyThree : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_twenty_three) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_twenty_three.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThree.familyPublishedTwentyThree
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedTwentyThree⟩
  objectArena := .source ⟨arenaPublishedTwentyThree⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedTwentyThree ⟨familyPublishedTwentyThree⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThree
