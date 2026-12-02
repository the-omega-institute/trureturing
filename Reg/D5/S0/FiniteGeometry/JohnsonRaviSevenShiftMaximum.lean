import D5.S0.FiniteGeometry.JohnsonRaviSevenShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! A source-bound audit of the two `B` factors in the seven-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaSeven : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 2 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 7 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (7 * (t - t % 9) + (t % 9) ^ 2 -
        2 * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)))

theorem emptyB_fails_seven : ¬ arenaSeven.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 2) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 2 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familySeven : Registration arenaSeven (type_of% (@result_seven)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_seven, emptyB, emptyB_fails_seven⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaSeven.Law actual emptyB
    emptyB_fails_seven
  dependence := dependence

def auditSeven : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_seven) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_seven.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familySeven
  realizationSource := none
  generated := false
  arena := .source ⟨arenaSeven⟩
  objectArena := .source ⟨arenaSeven⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaSeven ⟨familySeven⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviSevenShiftMaximum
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
