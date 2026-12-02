import D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! A source-bound audit of the two `B` factors in the fourteen-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaFourteen : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 14 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (14 * (t - t % 27) + (t % 27) ^ 2 -
        13 * max (t % 27 - 9) (2 * (t % 27) - 27))

theorem emptyB_fails_fourteen : ¬ arenaFourteen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyFourteen : Registration arenaFourteen (type_of% (@result_fourteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_fourteen, emptyB, emptyB_fails_fourteen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaFourteen.Law actual emptyB
    emptyB_fails_fourteen
  dependence := dependence

def auditFourteen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_fourteen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_fourteen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyFourteen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaFourteen⟩
  objectArena := .source ⟨arenaFourteen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaFourteen ⟨familyFourteen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum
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
