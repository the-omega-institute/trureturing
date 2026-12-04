import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyToTwentyTwo
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! Johnson–Ravi's ordered-triple maxima with their original source telescopes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyToTwentyTwo

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaNaturalTwentyToTwentyTwo : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 27 ≤ s → s ≤ 81 → s ≤ 3 ^ n → t ≤ 3 ^ n →
      20 ≤ min (t % 81) (81 - t % 81) → min (t % 81) (81 - t % 81) ≤ 22 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81)))

private theorem emptyB_fails_NaturalTwentyToTwentyTwo : ¬ arenaNaturalTwentyToTwentyTwo.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 28) (t := 20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 400 at hcount
  simp at hcount

def familyNaturalTwentyToTwentyTwo : Registration arenaNaturalTwentyToTwentyTwo (type_of% (@greatest_ordered_triple_count_twenty_to_twenty_two)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count_twenty_to_twenty_two, emptyB, emptyB_fails_NaturalTwentyToTwentyTwo⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalTwentyToTwentyTwo.Law actual emptyB
    emptyB_fails_NaturalTwentyToTwentyTwo
  dependence := dependence

def auditNaturalTwentyToTwentyTwo : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count_twenty_to_twenty_two) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count_twenty_to_twenty_two.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyToTwentyTwo.familyNaturalTwentyToTwentyTwo
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalTwentyToTwentyTwo⟩
  objectArena := .source ⟨arenaNaturalTwentyToTwentyTwo⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalTwentyToTwentyTwo ⟨familyNaturalTwentyToTwentyTwo⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyToTwentyTwo
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaPublishedTwentyToTwentyTwo : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 27 ≤ s → s ≤ 81 → s ≤ 3 ^ n → t ≤ 3 ^ n →
      20 ≤ min (t % 81) (81 - t % 81) → min (t % 81) (81 - t % 81) ≤ 22 →
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedTwentyToTwentyTwo : ¬ arenaPublishedTwentyToTwentyTwo.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 28) (t := 20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 400 at hcount
  simp at hcount

def familyPublishedTwentyToTwentyTwo : Registration arenaPublishedTwentyToTwentyTwo (type_of% (@problem_7_1_twenty_to_twenty_two)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_twenty_to_twenty_two, emptyB, emptyB_fails_PublishedTwentyToTwentyTwo⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedTwentyToTwentyTwo.Law actual emptyB
    emptyB_fails_PublishedTwentyToTwentyTwo
  dependence := dependence

def auditPublishedTwentyToTwentyTwo : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_twenty_to_twenty_two) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_twenty_to_twenty_two.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyToTwentyTwo.familyPublishedTwentyToTwentyTwo
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedTwentyToTwentyTwo⟩
  objectArena := .source ⟨arenaPublishedTwentyToTwentyTwo⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedTwentyToTwentyTwo ⟨familyPublishedTwentyToTwentyTwo⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyToTwentyTwo
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyToTwentyTwo
