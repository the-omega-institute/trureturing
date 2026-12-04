import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySix
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! Source-equivalent registrations of the two unconditional distance-26 ordered-triple maxima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySix

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaNaturalTwentySix : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ (n - 1) → 0 < t → t < 3 ^ n →
      (t % 81 = 26 ∨ t % 81 = 55) →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 26 * (s - 26))

private theorem emptyB_fails_NaturalTwentySix : ¬ arenaNaturalTwentySix.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 26)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)).1
  change ((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 676 at hcount
  simp at hcount

def familyNaturalTwentySix : Registration arenaNaturalTwentySix (type_of% (@greatest_distance26)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_distance26, emptyB, emptyB_fails_NaturalTwentySix⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalTwentySix.Law actual emptyB
    emptyB_fails_NaturalTwentySix
  dependence := dependence

def auditNaturalTwentySix : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_distance26) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_distance26.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySix.familyNaturalTwentySix
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalTwentySix⟩
  objectArena := .source ⟨arenaNaturalTwentySix⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalTwentySix ⟨familyNaturalTwentySix⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySix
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

def arenaPublishedTwentySix : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ (n - 1) → 0 < t → t < 3 ^ n →
      (t % 81 = 26 ∨ t % 81 = 55) →
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedTwentySix : ¬ arenaPublishedTwentySix.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 26)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)).1
  change (((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 676 at hcount
  simp at hcount

def familyPublishedTwentySix : Registration arenaPublishedTwentySix (type_of% (@problem_7_1_distance26)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_distance26, emptyB, emptyB_fails_PublishedTwentySix⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedTwentySix.Law actual emptyB
    emptyB_fails_PublishedTwentySix
  dependence := dependence

def auditPublishedTwentySix : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_distance26) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_distance26.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySix.familyPublishedTwentySix
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedTwentySix⟩
  objectArena := .source ⟨arenaPublishedTwentySix⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedTwentySix ⟨familyPublishedTwentySix⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySix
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

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySix
