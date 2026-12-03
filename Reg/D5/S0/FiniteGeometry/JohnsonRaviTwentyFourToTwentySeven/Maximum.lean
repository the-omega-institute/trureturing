import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Maximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! Johnson–Ravi's ordered-triple maxima with their original source telescopes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Maximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaPublished : Arena where
  signature := signature
  Law R := ∀ {n s t m r : ℕ}, 24 ≤ s → s ≤ 27 → s < 3 ^ n / 3 → 0 < t → t < 3 ^ n →
      (¬ 27 ∣ t) → t = m * 27 + r → 0 < r → r < 27 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * (t - r) + r ^ 2 - (27 - s) * max 0 (max (r - 9) (2 * r - 27)))

private theorem emptyB_fails_Published : ¬ arenaPublished.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 24) (t := 1) (m := 0) (r := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyPublished : Registration arenaPublished (type_of% (@problem_7_1_24_to_27)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_24_to_27, emptyB, emptyB_fails_Published⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublished.Law actual emptyB
    emptyB_fails_Published
  dependence := dependence

def auditPublished : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_24_to_27) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.problem_7_1_24_to_27.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Maximum.familyPublished
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublished⟩
  objectArena := .source ⟨arenaPublished⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublished ⟨familyPublished⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaAllResidues : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 4 ≤ n → 24 ≤ s → s ≤ 27 → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * (t - t % 27) + (t % 27) ^ 2 -
        (27 - s) * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)))

private theorem emptyB_fails_AllResidues : ¬ arenaAllResidues.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 4) (s := 24) (t := 1) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyAllResidues : Registration arenaAllResidues (type_of% (@result_24_to_27_all_residues)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_24_to_27_all_residues, emptyB, emptyB_fails_AllResidues⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaAllResidues.Law actual emptyB
    emptyB_fails_AllResidues
  dependence := dependence

def auditAllResidues : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_24_to_27_all_residues) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.result_24_to_27_all_residues.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Maximum.familyAllResidues
  realizationSource := none
  generated := false
  arena := .source ⟨arenaAllResidues⟩
  objectArena := .source ⟨arenaAllResidues⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaAllResidues ⟨familyAllResidues⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Maximum
