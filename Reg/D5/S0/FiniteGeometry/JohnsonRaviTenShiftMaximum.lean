import D5.S0.FiniteGeometry.JohnsonRaviTenShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! A source-bound audit of the two `B` factors in the ten-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaTen : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → 0 < t → t < 3 ^ n →
    (t % 27 = 4 ∨ t % 27 = 23) →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 10 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (10 * t - 24)

theorem emptyB_fails_ten : ¬ arenaTen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 4) (by decide) (by decide) (by decide) (Or.inl rfl)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 16 at hcount
  simp at hcount

def familyTen : Registration arenaTen (type_of% (@result_ten)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_ten, emptyB, emptyB_fails_ten⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaTen.Law actual emptyB
    emptyB_fails_ten
  dependence := dependence

def auditTen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_ten) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_ten.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyTen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaTen⟩
  objectArena := .source ⟨arenaTen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaTen ⟨familyTen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTenShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaTenAll : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 10 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (10 * (t - t % 27) + (t % 27) ^ 2 -
        17 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)))

theorem emptyB_fails_ten_all : ¬ arenaTenAll.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyTenAll : Registration arenaTenAll (type_of% (@result_ten_all)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_ten_all, emptyB, emptyB_fails_ten_all⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaTenAll.Law actual emptyB
    emptyB_fails_ten_all
  dependence := dependence

def auditTenAll : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_ten_all) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_ten_all.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyTenAll
  realizationSource := none
  generated := false
  arena := .source ⟨arenaTenAll⟩
  objectArena := .source ⟨arenaTenAll⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaTenAll ⟨familyTenAll⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTenShiftMaximum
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

end Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
