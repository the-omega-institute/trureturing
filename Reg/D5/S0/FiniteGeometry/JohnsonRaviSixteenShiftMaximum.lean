import D5.S0.FiniteGeometry.JohnsonRaviSixteenShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviFifteenShiftMaximum

/-! A source-bound audit of the two `B` factors in the sixteen-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaSixteen : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 16 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (16 * (t - t % 27) + (t % 27) ^ 2 -
        11 * max (t % 27 - 9) (2 * (t % 27) - 27))

theorem emptyB_fails_sixteen : ¬ arenaSixteen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familySixteen : Registration arenaSixteen (type_of% (@result_sixteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_sixteen, emptyB, emptyB_fails_sixteen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaSixteen.Law actual emptyB
    emptyB_fails_sixteen
  dependence := dependence

def auditSixteen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_sixteen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_sixteen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familySixteen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaSixteen⟩
  objectArena := .source ⟨arenaSixteen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaSixteen ⟨familySixteen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviSixteenShiftMaximum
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
