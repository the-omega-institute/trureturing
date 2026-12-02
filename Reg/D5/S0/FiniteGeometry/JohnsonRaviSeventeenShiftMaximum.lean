import D5.S0.FiniteGeometry.JohnsonRaviSeventeenShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSixteenShiftMaximum

/-! A source-bound audit of the two `B` factors in the seventeen-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaSeventeen : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 17 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (17 * (t - t % 27) + (t % 27) ^ 2 -
        10 * max (t % 27 - 9) (2 * (t % 27) - 27))

theorem emptyB_fails_seventeen : ¬ arenaSeventeen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familySeventeen : Registration arenaSeventeen (type_of% (@result_seventeen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_seventeen, emptyB, emptyB_fails_seventeen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaSeventeen.Law actual emptyB
    emptyB_fails_seventeen
  dependence := dependence

def auditSeventeen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_seventeen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_seventeen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familySeventeen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaSeventeen⟩
  objectArena := .source ⟨arenaSeventeen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaSeventeen ⟨familySeventeen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviSeventeenShiftMaximum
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
