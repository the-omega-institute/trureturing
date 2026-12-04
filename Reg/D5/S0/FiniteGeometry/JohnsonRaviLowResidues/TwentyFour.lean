import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! Johnson–Ravi's ordered-triple maxima with their original source telescopes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaNaturalTwentyFour : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 27 ≤ s → s ≤ 81 → s ≤ 3 ^ n → t ≤ 3 ^ n →
      min (t % 81) (81 - t % 81) = 24 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 24 * (s - 24))

private theorem emptyB_fails_NaturalTwentyFour : ¬ arenaNaturalTwentyFour.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 28) (t := 24)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 576 at hcount
  simp at hcount

def familyNaturalTwentyFour : Registration arenaNaturalTwentyFour (type_of% (@greatest_ordered_triple_count_twenty_four)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count_twenty_four, emptyB, emptyB_fails_NaturalTwentyFour⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalTwentyFour.Law actual emptyB
    emptyB_fails_NaturalTwentyFour
  dependence := dependence

def auditNaturalTwentyFour : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count_twenty_four) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count_twenty_four.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour.familyNaturalTwentyFour
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalTwentyFour⟩
  objectArena := .source ⟨arenaNaturalTwentyFour⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalTwentyFour ⟨familyNaturalTwentyFour⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour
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

def arenaPublishedTwentyFour : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 27 ≤ s → s ≤ 81 → s ≤ 3 ^ n → t ≤ 3 ^ n →
      min (t % 81) (81 - t % 81) = 24 →
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedTwentyFour : ¬ arenaPublishedTwentyFour.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 28) (t := 24)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 576 at hcount
  simp at hcount

def familyPublishedTwentyFour : Registration arenaPublishedTwentyFour (type_of% (@problem_7_1_twenty_four)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_twenty_four, emptyB, emptyB_fails_PublishedTwentyFour⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedTwentyFour.Law actual emptyB
    emptyB_fails_PublishedTwentyFour
  dependence := dependence

def auditPublishedTwentyFour : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_twenty_four) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_twenty_four.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour.familyPublishedTwentyFour
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedTwentyFour⟩
  objectArena := .source ⟨arenaPublishedTwentyFour⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedTwentyFour ⟨familyPublishedTwentyFour⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour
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

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFour
