import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Recurrence.Algebraic.LaurentSystemGcdPowerOfTwo
import Reg.Support.DependentFamily

/-! A source-bound observation of the first component before denominator extraction. -/

namespace Reg.D5.S1.Recurrence.Algebraic.LaurentSystemGcdPowerOfTwo

open _root_.LaurentSystemGcdPowerOfTwo
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

private abbrev signature : Signature where
  Params := ℕ → ℚ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ x n => x n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1 / 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := (∃ (x y : ℕ → ℚ), IsSourcePair x y) ∧
    ∀ (x y : ℕ → ℚ), IsSourcePair x y →
      (∀ n : ℕ, (R.readout () x n).den = 1 ∧ (y n).den = 1) ∧
      ∃ ε : ℕ → ℕ,
        (∀ n : ℕ, g x y n = 2 ^ ε n) ∧
        (∀ n : ℕ, ε n ≤ ε (n + 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨x, y, hxy⟩ := h.1
  have he := (h.2 x y hxy).1 0 |>.1
  change ((1 / 2 : ℚ).den = 1) at he
  exact (by decide +kernel : (1 / 2 : ℚ).den ≠ 1) he

def source_registration : Registration arena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨fun n => n, 0, 1, ?_⟩
    change (0 : ℚ) ≠ 1
    exact zero_ne_one

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.LaurentSystemGcdPowerOfTwo.result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S1.Recurrence.Algebraic.LaurentSystemGcdPowerOfTwo.unit
  realizationName := `Reg.D5.S1.Recurrence.Algebraic.LaurentSystemGcdPowerOfTwo.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x n => x n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.LaurentSystemGcdPowerOfTwo
    definition := some {
      owner := `D5.S1.Recurrence.Algebraic.LaurentSystemGcdPowerOfTwo
      name := `LaurentSystemGcdPowerOfTwo.claim
      path := #[] }
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "body", "body", "fn", "arg", "body", "fn", "arg",
        "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.Algebraic.LaurentSystemGcdPowerOfTwo
