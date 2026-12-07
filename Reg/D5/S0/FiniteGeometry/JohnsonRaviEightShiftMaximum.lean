import D5.S0.FiniteGeometry.JohnsonRaviEightShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! A source-bound audit of the two `B` factors in the eight-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaEight : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 2 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 8 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (8 * (t - t % 9) + (t % 9) ^ 2 -
        max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)))

theorem emptyB_fails_eight : ¬ arenaEight.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 2) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 2 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyEight : Registration arenaEight (type_of% (@result_eight)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_eight, emptyB, emptyB_fails_eight⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaEight.Law actual emptyB
    emptyB_fails_eight
  dependence := dependence

def auditEight : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_eight) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_eight.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyEight
  realizationSource := none
  generated := false
  arena := .source ⟨arenaEight⟩
  objectArena := .source ⟨arenaEight⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaEight ⟨familyEight⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviEightShiftMaximum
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
