import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5

open _root_.D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5
open _root_.D5.S3.Arith.Congruence.ZhangLComplexityEventualStability (complexity value)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ n => complexity 2 n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Observe the base-two complexity at the preserving witness and keep all
other clauses of the companion fixed. -/
abbrev arena : Arena where
  signature := signature
  Law R :=
    Admissible 11 violatingExpr ∧ Admissible 11 preservingExpr ∧
    value 2 violatingExpr = 40 ∧ value 2 preservingExpr = 74 ∧
    complexity 1 11 = 8 ∧
    complexity 2 (value 2 violatingExpr) = 6 ∧
    R.readout () () (value 2 preservingExpr) = 8

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, hlast⟩ := h
  change (0 : ℕ) = 8 at hlast
  exact (by decide : (0 : ℕ) ≠ 8) hlast

def evidence : Registration arena (type_of% both_behaviors_at_eleven) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨both_behaviors_at_eleven, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), value 2 violatingExpr, value 2 preservingExpr, ?_⟩
    change complexity 2 (value 2 violatingExpr) ≠ complexity 2 (value 2 preservingExpr)
    obtain ⟨_, _, _, _, _, hviolating, hpreserving⟩ := both_behaviors_at_eleven
    rw [hviolating, hpreserving]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    both_behaviors_at_eleven (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5.both_behaviors_at_eleven.__information_unit
  realizationName := `Reg.D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => complexity 2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5
