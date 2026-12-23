import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.DistanceTwentySeven
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! Source-equivalent registrations of the two distance-27 ordered-triple maxima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.DistanceTwentySeven

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.DistanceTwentySeven
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaNatural : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, (s = 29 ∨ s = 30) → t < 3 ^ n →
      min (t % 81) (81 - t % 81) = 27 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 27 * (s - 27))

private theorem emptyB_fails_natural : ¬ arenaNatural.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (s := 29) (t := 27) (Or.inl rfl) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 729 at hcount
  simp at hcount

def familyNatural : Registration arenaNatural (type_of% (@greatest_ordered_triple_count)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count, emptyB, emptyB_fails_natural⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNatural.Law actual emptyB
    emptyB_fails_natural
  dependence := dependence

def auditNatural : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.DistanceTwentySeven.greatest_ordered_triple_count.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.DistanceTwentySeven.familyNatural
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNatural⟩
  objectArena := .source ⟨arenaNatural⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNatural ⟨familyNatural⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.DistanceTwentySeven
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaPublished : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, (s = 29 ∨ s = 30) → t < 3 ^ n →
      min (t % 81) (81 - t % 81) = 27 →
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_published : ¬ arenaPublished.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (s := 29) (t := 27) (Or.inl rfl) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 729 at hcount
  simp at hcount

def familyPublished : Registration arenaPublished (type_of% (@problem_7_1)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1, emptyB, emptyB_fails_published⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublished.Law actual emptyB
    emptyB_fails_published
  dependence := dependence

def auditPublished : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.DistanceTwentySeven.problem_7_1.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.DistanceTwentySeven.familyPublished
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
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.DistanceTwentySeven
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.DistanceTwentySeven
