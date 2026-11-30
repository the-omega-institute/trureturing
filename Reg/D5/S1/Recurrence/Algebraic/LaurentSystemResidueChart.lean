import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Recurrence.Algebraic.LaurentSystemResidueChart
import Reg.Support.DependentFamily

/-! A source-bound observation of the 2-adic valuation of a ratio in the block. -/

namespace Reg.D5.S1.Recurrence.Algebraic.LaurentSystemResidueChart

open _root_.LaurentSystemGcdPowerOfTwo.ResidueChart
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev signature : Signature where
  Params := Unit
  State _ := ℚ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ q => padicValRat 2 q) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (e : Bool) {u w : ℚ}, 0 < u → 0 < w →
    Res u (inputU e) → Res w (inputW e) →
    let v := ratioBlock u w
    Res (v 5) (inputU (!e)) ∧ Res (2 * v 6) (inputW (!e)) ∧
    (∀ i : Fin 5, R.readout () () (v i) = ratioVals e i) ∧
    (∀ i : Fin 6, padicValRat 2 (4 + v i) = shiftVals e i)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hu : Res 1 (inputU true) := ⟨1, 1, by norm_num, by decide, by decide⟩
  have hw : Res 3 (inputW true) := ⟨3, 1, by norm_num, by decide, by decide⟩
  have h0 := (h true (by norm_num) (by norm_num) hu hw).2.2.1 0
  change (1 : ℤ) = 0 at h0
  exact one_ne_zero h0

def source_registration : Registration arena (type_of% (@chart_transition)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chart_transition, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    change padicValRat 2 1 ≠ padicValRat 2 2
    have h2 : padicValRat 2 2 = 1 :=
      show padicValRat 2 (↑(2 : ℕ)) = 1 from padicValRat.self (by decide : 1 < 2)
    rw [padicValRat.one, h2]
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@chart_transition) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S1.Recurrence.Algebraic.LaurentSystemResidueChart.unit
  realizationName := `Reg.D5.S1.Recurrence.Algebraic.LaurentSystemResidueChart.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => padicValRat 2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.LaurentSystemResidueChart
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.Algebraic.LaurentSystemResidueChart
