import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumContext.HossainTwoSquares
import Reg.Support.DependentFamily

/-! Source-bound registration of the claimed maximum in the two-square arrangement. -/

namespace Reg.D5.S3.QuantumContext.HossainTwoSquares

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuantumContext.HossainTwoSquares

set_option autoImplicit false
noncomputable section
universe u

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ n => 1 + n * Real.sqrt 3) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := IsGreatest quantumScores.{u} (R.readout () () 3)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hle := h.2 result.{u}.1
  change 1 + 3 * Real.sqrt 3 ≤ 0 at hle
  linarith [Real.sqrt_nonneg 3]

def sourceRegistration : Registration arena.{u}
    (IsGreatest quantumScores.{u} (1 + 3 * Real.sqrt 3)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change 1 + 0 * Real.sqrt 3 ≠ 1 + 1 * Real.sqrt 3
    have ht : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    intro h
    linarith

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.QuantumContext.HossainTwoSquares.result.{u})
      (type_of% (realize signature (fun _ _ n => 1 + n * Real.sqrt 3)
        (fun e => nomatch e))) Unit Unit := {
  unitName := `D5.S3.QuantumContext.HossainTwoSquares.result.__information_unit
  realizationName := `Reg.D5.S3.QuantumContext.HossainTwoSquares.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ n => 1 + n * Real.sqrt 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumContext.HossainTwoSquares
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.QuantumContext.HossainTwoSquares
