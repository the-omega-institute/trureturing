import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFive
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! Source-equivalent registrations of the two unconditional distance-25 ordered-triple maxima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFive

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaNaturalTwentyFive : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 27 ≤ s → s ≤ 81 → s ≤ 3 ^ n → t ≤ 3 ^ n →
      (t % 81 = 25 ∨ t % 81 = 56) →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 25 * (s - 25))

private theorem emptyB_fails_NaturalTwentyFive : ¬ arenaNaturalTwentyFive.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 28) (t := 25)
    (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 625 at hcount
  simp at hcount

def familyNaturalTwentyFive : Registration arenaNaturalTwentyFive (type_of% (@greatest_ordered_triple_count_twenty_five_unconditional)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count_twenty_five_unconditional, emptyB, emptyB_fails_NaturalTwentyFive⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalTwentyFive.Law actual emptyB
    emptyB_fails_NaturalTwentyFive
  dependence := dependence

def auditNaturalTwentyFive : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count_twenty_five_unconditional) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count_twenty_five_unconditional.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFive.familyNaturalTwentyFive
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalTwentyFive⟩
  objectArena := .source ⟨arenaNaturalTwentyFive⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalTwentyFive ⟨familyNaturalTwentyFive⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFive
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

def arenaPublishedTwentyFive : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 27 ≤ s → s ≤ 81 → s ≤ 3 ^ n → t ≤ 3 ^ n →
      (t % 81 = 25 ∨ t % 81 = 56) →
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedTwentyFive : ¬ arenaPublishedTwentyFive.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 28) (t := 25)
    (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)).1
  change (((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 625 at hcount
  simp at hcount

def familyPublishedTwentyFive : Registration arenaPublishedTwentyFive (type_of% (@problem_7_1_twenty_five_unconditional)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_twenty_five_unconditional, emptyB, emptyB_fails_PublishedTwentyFive⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedTwentyFive.Law actual emptyB
    emptyB_fails_PublishedTwentyFive
  dependence := dependence

def auditPublishedTwentyFive : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_twenty_five_unconditional) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_twenty_five_unconditional.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFive.familyPublishedTwentyFive
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedTwentyFive⟩
  objectArena := .source ⟨arenaPublishedTwentyFive⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedTwentyFive ⟨familyPublishedTwentyFive⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFive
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

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFive
